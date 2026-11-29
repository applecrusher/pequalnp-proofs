import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78612__k10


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

def rows_I : List ℕ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 24, 24, 24, 24, 24, 24, 24, 26, 26, 26, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 38, 38, 38, 38, 38, 38, 38, 38, 38, 40, 40, 40, 40, 40, 40, 42, 42, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 17, 7, 17, 19, 21, 25, 37, 41, 49, 7, 14, 19, 7, 15, 17, 19, 23, 27, 39, 43, 51, 7, 14, 21, 37, 7, 15, 17, 21, 23, 29, 37, 39, 45, 53, 7, 14, 15, 23, 30, 39, 46, 54, 14, 25, 41, 15, 17, 25, 27, 29, 41, 43, 45, 57, 14, 15, 27, 30, 43, 46, 58, 7, 14, 15, 19, 25, 27, 31, 41, 43, 47, 59, 14, 15, 29, 30, 45, 46, 7, 14, 15, 21, 25, 29, 31, 37, 41, 45, 47, 61, 17, 19, 21, 25, 49, 17, 19, 23, 27, 30, 51, 54, 58, 17, 21, 23, 29, 30, 53, 54, 7, 14, 19, 21, 23, 30, 31, 54, 55, 62, 17, 25, 27, 29, 30, 57, 58, 14, 19, 25, 27, 30, 31, 58, 59, 62, 14, 21, 25, 29, 30, 31, 61, 62, 37, 41, 49, 17, 37, 39, 41, 43, 45, 49, 51, 53, 57, 39, 43, 46, 51, 54, 58, 7, 19, 37, 39, 41, 43, 47, 49, 51, 55, 59, 37, 39, 45, 46, 53, 54, 7, 14, 37, 39, 46, 47, 54, 55, 62, 41, 43, 45, 46, 57, 58, 14, 41, 43, 46, 47, 58, 59, 62, 14, 37, 41, 45, 46, 47, 61, 62, 17, 49, 51, 53, 54, 57, 58, 19, 49, 51, 54, 55, 58, 59, 62, 21, 37, 49, 53, 54, 55, 61, 62, 25, 41, 49, 57, 58, 59, 61, 62, 29, 30, 45, 46, 53, 54, 57, 58, 61, 62, 63]
def xs_I : List ℕ := [0xaaadedeaebdb959756afffcbfffb72b97ababcbffffab7fd2dffc5bffeffeffc00000000000000000007ff03ff000000000000007ff81ffc07fc007fe1ff1fe, 0xd556161fb52c7f6afdd5daff25058feea7ef53f8488f5f6ffe493fe499fef8280000007f8000ff03fe07fffc00001ff01ff80ff000001ffff8007f8001ffe00, 0xe7f81f73063ee64cfffe9355498fdcc4c7f7f9509ddffa4756913fffdf94d94bff807f8000ff0003fff80000001fe0001ffff0007fffe00000007ffffe00000, 0xf9ff781c183f7fff99191c268e17eff7f4c462611eedfff6fffdeac911289283ffff800000fffffc00000000001fffffe00000007fffffffffff80000000000, 0xfe7fbfbffff03830e061e0b8f067f7fbfff9fffff0f06478991e5311e24f24f7ffffffffff00000000000000001fffffffffffff80000000000000000000000, 0xff9fdfdfdfbfbfbffe7fff3fffbe0703070183821f018780e1e09c1e04700703ffffffffffffffffffffffffffe000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x28
  | 5 => 0x613
  | 6 => 0x114f
  | 7 => 0x7b5
  | 8 => 0x31
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xf576ec9af2e0b3e0ec2bcbace8c1ed06db2e2f7bcf6e091ecb8ce812c1eea11ac0f71825bfd5b8d2baea55bbb92db7a7b6f73d35b282b1b6b1d1ac62a99186649ee4edf5987955d792dbef349272b72d80b97b717c3dea805728fae9501817b845a53a5d455399d3443dc35e3ed9982b3c012a003af8a1ee31d8e3ff2e866b26288bc3e02495ea0c233eedcd1bc001101ab9914e14a98dff069c6b8b00682c22
  | 5 => 0xffe46f14ffd6dc24ff82253aff710053ff6fe371ff6157ddff5c1275ff105cb0fef88066fef6c55cfe8fd1f7fe66914afe5db38bfdf93359fd85da61fd1e7b4ffc976a87fc8c4b80fc343ee2fbe83436fbe0fe40fbd63d83fbc48ba8fbb5a349fbb3f7b8fb8f175bfb88b4e1fb64e625fb197ba8facbaf32fa8e3cdafa59b780fa49c5a4fa476e75fa13804cfa05343ef9e56fcbf9dc8a52f9aeb569f946d33df931bff4f8d327cbf8b231abf89683f1f8525e5bf822bc54f81ed63bf7ae1a5ff733a7c6f7307a03f6e5fdb0f6de2ba6f6cd0e26f6bc76eaf6b185cbf6a38050f6848dc7f681e3bbf65fb756f648e0dff634c987f632e9eff61edd6af5f3ee23f5eda0e6f5a27e84f58cfd43f57f1fd3f547d5e9f5281188f4f218d3f4d1c125f463a7ecf462f8a0f44d10d3f417d8d8f3e0d9b5f3dbf2eef3b74f15f31f9791f2c5c06df25bed5cf23fd8faf234ff97f2297555f20aaf95f1c6a85bf1bc3cc7f15e540cf1029912f0c84fc7f0998efcf0345221f0089a09efeb3748efa67b2befa3a668ef97d9c3ef7d9cfcef19ab59eee7b205eec3c271eeae1088ee74f61aee53fa41eded1107edcaa947edc88ecfeda4e9e8ed4f4d91ed4758ffed04d1f1ecfb1c70ecf5b875ecc89fc0ecb6c9eaec713a6eebcb830ceba0b972eb274fcdea2753b8ea05c394ea0230f8e9f4cd9ee9bda3bbe9bbdd97e99c3824e97369f1e970ae3ee94e2716e94c8b6de93e5a0ee8e75a30e8c6f554e7cdcd8de7ac4504e75c264de73fa57de7367e93e71595a9e708ddbae6ff388de6eee27ee6782979e66621a5e65fcee6e652f95ee60811cce6038602e5a915d3e5809edde51ddc48e4fd98c1e4ee0608e4d1c106e4c204f3e4288ef9e4270c15e4108c8de3ef705de3ea1045e3cd550fe3c370a7e3aa608ae3a348a2e39d1daae38e6208e37ec4f9e3780d49e313881ae3026d09e276d29fe26a9a97e24f1968e225eaa5e21f0664e21171c1e1e9d521e1cc5eafe1a72e77e19efcc5e1927f49e1862dfde17fba7ce0b4e4a9e0a3f44be0536fe4e035e504e030dd99dfbfa68adf4cfb73df21d501df037bb3df01370fdea66ed1de90a392de826b0ade4cff5eddface12ddea1781dda1c678dd8feda4dd417319dd26aebbdd14fac0dd09ca66dce2fb40dcb7aaa6dc991e53dc66ec86dc579cfbdc503ad2dc122273db9ac35bdb9549f0db663093db43439ddb3b414fdb172da0db148e24db035a69daf905cbda3ab6d3da2931a8da200fd5d9f863e9d9dcae6fd9d801c7d9cf3b7cd9a6036ad99d048ad999e246d9838ee3d97b02a1d90d5a1cd88f4315d80b892fd804364dd7fbf4f8d7f14765d7e19780d7cd20dad7af9d52d74f1aafd74230dad6fd07fcd6e427f8d6a96578d6a38e7ed67cdaaed677b6c3d672b993d65dbe59d6178e38d5d09b1ed5968f7fd58adf77d58ad968d5213927d4ad2ec3d43cfcb7d3ee0c9bd3341fb3d2f9121cd2c6aa1cd2645cf4d252f299d20e0049d1ca2dfad1ae0821d154d463d0cc9939d0af1a57d06f591cd0626ebbd05404c1d03a6accd009123ecff74ae1cfc83ed0cfc83439cf817ec8cf7ddaffcf2f6e63cf28ec63cefc8736cee31941ce8ee4b5ce618b81ce5ddff8ce4369e2ce347267ce1548d3cdf9ef6ccdef344acde24142cdd47550cdadef93cd9707d9cd875ee0cd28dd46cd24b5ebccca4f5fcc9ee67dcc982e3ecc64e970cc53fed7cc4bd13ecc487dfacc30ac8ccc0a21e8cc027559cbd4cf0fcbba13fbcb9a9873cb8013e1cb61667bcb53a18ecb515108cb17ff12caf6895dcaeb28aecae10c6fcac4c27ccab37727cab1f504ca557052ca4854f3ca28dbe7ca075cfdc9fe1cc9c9a12e05c996a40ac984e30bc9322f14c8fb5c75c8e0fd87c894f215c892fa63c88aa0dcc864835fc84a31c6c76de702c767f908c70b082bc6b4ab80c67e2c7ec65dc016c62e5366c6229bedc6164474c608dba7c604c711c5cc15c6c5be31a1c5bc06b5c5ae7bd3c5971f33c58a098dc57a8009c51d320dc50054cfc4e8c1bdc4da9e75c4d18907c4818d93c473e0f9c44ca456c42a4a6bc41a16afc40d05fcc31f9ea0c30f3080c30e97adc2fedba0c2ef29d2c2bf8ff0c2aee085c295d9c1c287502cc2790a6fc2767a36c23f8e5bc1b4f6aac1a548d8c172f741c12e9597c12931d2c1056025c1024c88c0fabea2c0ed1525c0bf58f2c09d2e91c079aa7dc06b13a2bff2c403bfd5b8d2bf5ff604bf4795abbee123f2beb6440fbeb40c2dbe6e0099be4dffc5bde85761bdc9ce44bdb5f4c2bdad9282bd90af3dbd4c3261bd48597ebd1c81c3bcbbe2bebc90d888bc88be8cbc59d245bc371c75bc16ba94bbbe7885bb9f790abb9ccd46bb548383bb06c3d8bab022b9baa3e96bba931e59ba8667f4ba734106ba4f4094ba42f6c2ba383292ba0f3a9db9c86706b9b07b10b9aff40eb9901914b93e7ad9b93035bab92db7a7b8dfd362b8d22377b8b8925cb805458cb7ad271ab7a5fe9ab783b0d4b764f480b7353fa7b6d8feeeb6d6918bb6c4c425b69c25dcb67b38d3b64930ccb62a1e0cb622c6dfb5dfad45b5cf3d10b5ca7b24b4b22ed8b48c0818b4872a2fb476adaeb4249499b41f19ffb41c6ff3b41a560ab3fbc23db3f0ce79b393615fb38e7a5bb3815df7b35dc327b34fe70db34848d6b3461936b341797bb30b283eb2f3807eb2e26221b2d7f963b2ce10c9b2a2694eb29bbe34b2728b8bb26f3a56b24ce9f4b20ac766b1b26510b1adb012b1ab6f5ab179cdf2b16ad28bb1449992b1385d27b11542a9b10fbeecb0efe199b0a0368bb097a74db0234e19b01518c3b003ec7dafbf80fcaf6dceddaf26e996af155621aeeff031aeb8c9ffae5d8032ae3e8a2dae240b3aae198cf9ae143c15ae047453ade28b8eadc76976adbcca24adb70c5aad55ca3fad4d7a0aad0b8557acc3da9faca2cb1cac975186ac94c334ac372aecac29c09fac040574abc94888aba7af84ab923c9aab5dd422ab568edbab4b4fa2aac39b81aab1bee7aa991086aa8d1091aa7c5cadaa5132eaaa20e90baa14beeeaa13116baa0989fea9d814daa9c689dfa9bb5faea99ae98aa99703f1a9192ecea9144938a8e3e68ca8a9966da86261d9a84f92c0a84d6221a8421b99a7bd88eca75a8c28a72f9620a70e19eba6ef50dea64a1436a630730ca62f99daa60030aca5ec4b7da4dcbd3aa4afaa2da4a369f2a4a0915fa472f386a47035bfa404cfa2a3b2ea3ea34a7bada347f22ba2e2ade4a2ce630aa29d50b4a26b2ba6a26638e3a25c8e7fa243d96da2337466a1a0fd12a170e5dca03279d1a017f7f79ff05cfb9fe9a5a09f91cdf39f83952c9f4c20d69eda97209e9994229e50bd4e9e3cf4e29e24e5939e15052a9df04dcc9dc564a19d5da8539d48954c9d40642e9cfcbdbb9cea49309ce278569cd7e3b49ccec4629c9bc3479c8642989c730dc79c5e12ae9c5a5eb09c57b4a49c237ab69c137b139bf1de8e9bcad0cb9bbb6e109b83c9b39b308d1d9b200a859ade7e9f9ac13af39a8230989a7167849a463320999495fd998755c5996971049945abef98ea848d98b99fe0987e1cbe981935c5974b03c09718a15a96f54e639683e28e9683b22b966646339659de5c961181c795f03e4b95a11c1e959a22429580bd9e954a2fd39445f42e943b37d0942aa65d940923b59401de9293f2b9bc937d8adb93637619936090b49333f652931cfb4e9305e8a892cb9491928868ee925f9d309227984d91ddeaaf91b55963913ddb869116518f90cb798d90bb5d1d909b982f908457e79076b3c2901365c18ff48dae8fda3cb18fa975598f8ff3638f89fd3f8f665c478f6374b18f5b8d578f44b8788f19a8348f0ff81f8ebdb7938eb626198e9c4cb68e8743df8e5c31f28e5668cf8e560c168e1e638e8de443bb8d8b77988d82ff038d75c2dd8d14e7998cc180dd8c88fc698c60dd3a8bd7793b8b94bf5b8b8e7a6e8b5f655b8b4fdf7b8b3ecc728b2cc42f8a6c64bf8a4677e48a134d6e89df2b2889c1aa9f89c0f4f88992d10c8982893b892e8c1488df972188875de3882ccbe6881a6d0587ef7b7587a234c0876e299b871f6f43870b3f0587092614869b39918695e8ad86956e5186882aa08656dd44863b07b18635632486306ccb85b80dfd85aed4a5859b58d1856ef74f855d2ae48530dabc852f5ebe842a371d8369ac0c835a0a3583394dc88311edf28273401f824d50928232574781e410dd81db08e2813ed083811f201b80c4cafd801930307fc703577fc4594b7fa9aa1a7f883bdc7f80fa647f6b9b8f7f4924d67e6c1c087e5078537e4e562f7e410bd47e36fd9d7e17b8257e0affd17dbf8d8a7db2b0be7d88e3d87d87df987d7dffb37d1343757d1289407caf65cc7cabb62c7c96241b7c66bf297c44d0b67c15271b7c0b79ca7c0135fa7bc99ec37ba365ca7b96e3dc7b66634f7b645a7c7b458d6b7aeeb8c47a95ee8d7a7983fd7a60b3577a6023fd7a2c5af77a2a4caa7a16ecd979dd445b79ab62f4798328b6796691207900850f78f3cdfd78cc724878c27179789efada788c247a785eae2c77c46f7c7754cb73774b3cd076ff604776facf8b76f25dfa76a435aa76723c8976403735760b38f475be6d6f759742dc7569aa9575674ee87533a2c7752c84347517d78f7505b3d874f22d6074acccce749d94a474794d1c74738b267404254e732f06b972dbad5b72c7c0b472c1714972bbc90f72b90870727b6d2c727401d572463f567236a23d71ea3e5371cb227171546bd371344163710586fe70f4a54970ebff6270d098d270a4e35b702ac0266ff4dfba6fef4a696f055ec36ed3b25d6e85cfa36e48a8746e2033046dc2e8716d0470cd6cfc1cec6cd44c756cc9dd4f6cbfc7036c69b93f6c6158416c5643306c33c60b6c08c1c76beb547b6bc6ba536bbd5b1e6b918ef86b4f07a16b2124bf6af02bb96ad0ed9d6aa4ce896a5dfe2b6a2e145e69a8ba89699cf9de695fe5f9694ebd0568fbc15f68f8605a68f4b38168e4d8b2689936cc688108db6880d3cc6844890c683973ab681dd5e1681d536e67b08f25673279656731902966fa630166f9e51866f356de66d8767566caaf2b66bd142766b9989a6669244b66025c2365e7c67165df94ca65a88056659f9984659ee29b659af2ef6577380064ec0bf464e0fcd064e0110c649d63df643560fb6407472d6404e37463e3add063ca261263b5f62163aa7e2363a344d763743cbd6330c0fd632b0a69630358996231baa66209257c61cf3a25619d20b46186176461603aa9611883b260ef88f560e27e6360bdd46460b97791608bed6b60783b195ffe89d55ff599b95fcdf9345fcb5d985fad97bf5f7500ed5f74c8c25f1bfe9b5eaa22725e90b32c5e4a2c5c5e3a9a0e5ddba2bd5dd17cc35d8e42375d8189155d1e0c005d13dcae5d075e655cc3cc985caecfd75caa53555c84a3ac5c848e3e5c5744de5c09412f5c0281335c00b91a5beb49865bdbb6cd5bbf71cb5b7959f65b021d165ae891aa5adbe2565acf74f95a89afda5a802e885a65df7f59f1b58f59a5a01758e9162558e4dbb158d627205892321d5891468358671b5257f9b816577bed67577b6a1d575f1ef657553de95740a3745722273a570ef70e56f4dbac56c1afe456a7090f564f909e5620c25355d5237b55a513385590136555264e1f550d53bf55082a095505220054e34e62549de6bf547d9e69544e1d56544e0979542c45625425f39953e9237553b1240c539aac93539764cd538515ea52bc7b4a52b88a9352b65ed25294e19c52931def5283c7c652787f565262b9385259e1e3523dd20551fa41ad51b18263518aeabc51826d78516f49f75133a50b50923379508cc5f1507bc8fe505e7dcd501817b84ffdc8624faaace64f9dafbc4f8dd6684f633a5d4f5b937c4f552d744f3765fe4f0d135e4efa44074ee6454e4ebd018e4ea7fbcb4e9c1c684e75783d4e6759cc4e53298e4e264c964e169b604de9bb594dddd3364d82f23a4d70aa414cf3b1f44cebb5804c9615294c50a4884c332bc24c0d19604c048a8d4b4e6c944b4760114b2143834b1281714adb2e8a4abb5e344aa376d94a9607374a7a91784a6878d749f63f8749bcc79e49b9dd7c49a84f4a49a29a174988124f49720573495aa5a9494e14b0491dc3144912bbf748b67f15488cfa48482324bf4820334f4804d74147e39ee347cac40f4793824b477b2ac14771881b47645955474fc68e470c43d4464608af4623739446033de545f023dc45d8477445cebc3c45cd4a9a45bef84545b09662459a203345829ba0457b97b9456d9a9f456296224543677c453cd64a4519213744dabbd544a71408445b54d5444a1cce443a22e743e3438243c6edc343bd9a2443a56d9943769bd043529a354335e509432ebbfc4311894c42cd451b42bed57042b2a47e429f5cf04270f89542203e0541ae380f412d343540f7377440f34d7d40cc0517409e99ad4095b3ad401b747e4007a3b03fb21dd23f98b6333f669ba43f5752f93f00da303eca3f703ec932743e89b0f73e720abd3dbb87883d8499d53d33f9783d314f6c3d2ebf333cf340c63cddb70d3c75931a3c4d108a3c35b73b3be841043bbb75af3b8cef603b7ffdc73afbf7be3ae9f57d3aad481b3a830e3c3a7e0ddb3a1fbce039cf3ac839ba87a639b2a04c397988f639642afb394842fa3926f61638e2785b38c011fe3871c6a7385bc30538590d8438375a1437ec65e137da4f0d37cc337137c21ad3377845db374dba8a36df469536aa2c3c368aa7323679396d36659c4f365cfdb135eae34a35a322693569354035569ae5354e0d62354b6356353c36e4353264db34ff4b1234a294cb34a049b2345061cf33b9fe8c33a5e42133681bc33367b01f336147aa33602613335c515133497d55332f7b003301db2032f4ac8e32e59e4b32d9798132c9594932b1e460329d85473296d333328699533285073c3273622732646e0131df202a31a4f2bb31558e53312e3d9a30fceb6230d3bb8130b7d5fc309fb16c30404ae330372839302cc33b301962602fe0cb8e2fc74c162f8a29c22f4e9e002f4419502f248cce2f0619bb2efea8882ee099892ed75efc2e65b3182e37b7be2df983bc2db027442d9aa71e2d8fc6b12d8d6ab52d89d6a12d5465e82d2397242cf919c12cc396942c77c4272c7184d02c6aaa0d2c6783dd2c2a2e512c2024712c14b71a2be6dd562b9fe45b2b8ddee62b439cab2b1cea452adbe3f02ad8007a2a9593582a8703852a868edf2a82a9572a4a86e92a389c842a2aaaf82a10e82229a602d029808cf4297b0976294e322229332b5628fdeec628fbf4e028d9de5e28c5f5582891071d28760e4c285b9a18282a68ec27c01b912728e079270cc75826857f472676005a266c431325a06854255e62b225549e3a2515bf712506e23c24d9d79524c90c1824a4439e24a05ed0248ecd27247acb66242c58d92406773423d38a3323cc1b5b23c8f3362342df15233eedcd231a4c3422c9e91f22a605be2290dbc8226a276b221ccf662206411121c2f82a21b734c0219f6fac217476af2118990320ca486e20079da32000a2f71ffd2d871fe024e21fd2b31b1fa6e6e61f5baeef1f508bd81f4d01c11f1fecbd1ed204ad1e86921a1e3be6751e15cbfe1e0037281dfcfef11db0f7281da1678d1d3e02cc1d32d4141cf1ea271ccb2e641cc185701cb2bd161ca2422a1c5f80801c0a609d1bf02e561bbd50c91ba945991b7e70041b574f3a1b51862a1b3d1fd11ae1ac5e1abb85311ab6d7f51aa494a91aa1ea9d1a8004751a533f071a37416b1a13f50519e7593119b1c05a197e8e13195f53d21938301318befc1218a4208e187854241851135418363fd91833ca6a18245af0181dde86181c103f17ddf2cd17d023f617c4de5617c3a09117bb912f17a3239c17a08f3e177a12aa172f7311172445b216a9cb0d16a9a28616a5fe7d168317e2167822331673b30d16427adf15d96540158b671a15797ff0154a1736153ffbff152aa5a71524197814e745b614c5e9c3148aaa8e148053771462cee8144f54ae142a6623140ea45f13d589a813ba483012f74d9611d3efcd11c9ef92118e837811603f091133c4e11101cab510b9effc1083f99310833155106e1279104e652c0fbab2d60fa837ed0f875aa10f7cfae00f767cd10f6ca4d10f5ebf2d0efa838d0edc6bb70eb972a40eb8f89d0e9339ec0e7eca170e746bc70e59a5b40e2752290df67ce60ddb7e7e0d958d6e0d943e0f0d681fcc0c6434930c590b630c540ba50c421ddf0c2cfd4b0c10b8490be13cd50be0617a0bb127980baef1940b97e6aa0b3ea8c40b2a0aff0aa932700a9a84be0a9281ae0a8eb3be0a763ecb0a733b750a310f70096e6d4d096c8f11095fe267095f6f920952ca120917ae3e08dc164108c73e130887ecdf08697ca8085b74160837b8a40813388307e5e03d07c4dc1007a90de2079f364a0773002a0734d8b807307bb306cc64dd06b5a2c60660b1380610c037050c145304de7e3c04dc377f04dbee03044cf59b042aa337041a6a7704199dd903cb749c03a5ced5038a71e4035c48cd035991f60328244503213df10301fe2d02c531f302a7c072025ea80c0240e8ba024012c6022bd8140204e70901ef1fd301c3840201a235ad019ba2f70164ffbe014e2daa00e909c700ac1584009d4b1d0082403c001a3be2
  | 6 => 0xfff9996dffea3ac7ffe19f08ffd031e8ffbe2025ffb7bd62ff922af5ff710053ff6e8e0eff58073eff2d57c2ff29fc6eff245c72ff237848ff105cb0ff0f90edfef065d2fed521c0fece9812fec644c4fec1d983feb248bafea6325afe84bb4bfe66914afe63ce86fe622245fe4a2f76fe430d44fe41b1dcfe2f88f2fe2f4240fe2f31d6fe2dfbfffe1b6c4afe1912d3fe145984fe019efcfdff22b7fdf877f8fdf01faafdea9437fde7271afde5d1e1fdc6cf98fdc03b6ffdb57d0efdaf8bf7fd88a3a3fd763dfffd701e57fd6c979afd687344fd5791a9fd577eeffd495314fd469528fd4557e3fd26f2f3fce6294cfcdc2994fcd70b26fcbfca2cfca71310fc976a87fc81ed14fc767de3fc6ee369fc6e09f5fc608eb7fc425495fc3f168bfc3dd9bdfc25ff33fc0f71c1fc0ced07fbff0a7efbfb3acdfbe2d727fbe0fe40fbc588fcfbc579ecfbc1d4f6fbb75b8efbb24d08fba4f1b1fb8dae0dfb841e0ffb7b7ffdfb5c5b98fb53e9f4fb1963bbfb18cdf0fb0fb17afb0e8f3ffaf78878facf4ad3facd58f3fac1d01afabccfd4fa9691defa7a9518fa58df78fa476e75fa444d85fa39d290fa37003efa17c5f7fa08ea41fa066e1ffa02c692f9e310cdf9bfcc79f9bcd3bff9adee51f99f6346f998ec2bf992f2b1f98b62d0f97f101df97cdd09f95f11b9f95a67b6f9557169f94dfe30f931bff4f92cab5af9297562f9250210f9146f3af90a33faf907c1acf8fedf92f8e1403bf8c90b0af8c840d8f8b73e73f8ad3fe7f89683f1f89362fcf88a4b95f8879c4ef8862a7df87ec456f8799ec7f870c4c5f82040ddf81d9996f80f4aa5f80eb0f7f7cb0376f7c8dfe5f7c79420f7c3ce8cf7c26503f7b9fd48f7acee38f7aa06e7f796fdfaf7915ecbf78fdf86f78329bef780d39ff769bd95f76525dcf75ec116f74a40d0f7386f1ff733a7c6f7220207f70bb80cf6c64d7df6b7dbbcf6b1f2ecf6ab15b0f699ad03f69789a9f691b646f6846285f681e3bbf6781866f654a53ef64eca21f64ba00df63e74e1f631b178f6217c30f61edd6af61bc6daf610038ff60ee386f60ed0d7f5d9eb48f5b87b83f5b399a0f5abeeb9f5a30e54f5990609f597f348f52608b5f51a6b42f50bcf87f4fed11df4f49a07f4e80b9ff4e497aef4e07f94f4d93533f4cf6ddcf4cb7487f4b5f0dff4a9e835f498e5d6f4784887f470bbd8f46d79d3f46147f1f45c0385f4481ff9f4358c13f4224b48f4163cb1f40b331ff403e6b2f3f971a2f3f623a7f3df56fff3a18e05f37ea528f371c36cf36f4605f3697182f36811bff36486c5f3595e1ef34f76b9f33d7b75f330dd83f3254f45f324a245f31f9791f31ce6cdf3100c83f2d66ff9f2d423b9f2cec948f2bf7022f2ac6a76f2a0417ef28d7391f27d4d2cf278899af25ec978f20a8875f2015b89f1f6bb1ef1ef129ef1ec2713f1e34d5ff1e1b875f1d5d47af1c5c5e0f1a7bf5bf1a63ed7f1a2373ff18d10c3f181dfc9f173428af16e7ca7f141a633f138c20df12c1f85f0efb384f0e773c1f0e45d7bf0dace39f0d5e848f0b71af5f0a03159f064c231f0589db7effd5794efe37f56efd81cbbefcd717befcd56caefc7c68fefb8c7ecefb2b358efa7032fefa51874ef975caaef7112f8ef5ddd51ef2c92b8ef21b48fef0b9b1feef31b8eeeb39343ee9bac73ee65e9a2ee627d0eee5e8300ee0e6bfdee0536a7ee00f8b3edfa0339eddac1dcedc88ecfedc0be1eedb816a0edb0f805eda2998ced983e41ed821151ed7f2110ed7eb980ed78a6feed76ce22ed6d878ced6d4e03ed65329fed59af38ed39341ded311794ed1eeb01ed0dac11ed07f538ed04d1f1ecf5ed90ecd68f9decb741b5eca9d97cec818520ec6fbe5aec605f8aec5bb619ec568bdbec4aae6bec151db6ec1493dbec0eaec2ebf89ee8ebf0a385ebefc289ebec0a73ebe81a18ebdb169febc6cf1aeb8920eceb7c705aeb7153ddeb5aa41eeb274fcdeb273d66eb209233eb1a662ceb1a36aaeb197b41eb11fc3beaf0adf5eada21c2ead4953aeacaf7cdeac0da97eabd89bceaaa769ceaa2d2f1ea95b6d5ea8b79b0ea8a5f87ea7e67f3ea7c5214ea7545b7ea676b35ea5fa674ea5ce619ea54e45fea4f0f6fea4b14b4ea43575cea402968ea3f5902ea2753b8ea1d76baea1333eae9fb45bbe9f5ac69e9e87256e9d6a9e0e9cea66fe9bad079e9b5c222e9a565e7e99d20e2e9822193e97e1bc0e97e0b90e9781ba2e976178be9586db6e94c7db4e94c508ee93f82a3e93d20b5e90b83ace9069037e8e61d25e8dd5070e8c67050e8a04cfee8590b8be844e356e842be58e8361f97e82488f8e816e6a1e80881ace8002379e7f0109ce7d8da0de7cdcd8de7c485eee7baae1ee7b567a8e7a080ede799dc63e77a0f2fe7674bb1e7624992e75e1f22e72e4f28e71747a2e71595a9e6eee27ee6e3fda1e6e1a1dde6ce9533e6af4698e698c980e6967dd4e60811cce6038602e5fcae4ae5f6dc56e5e2b291e5c84348e5c5409fe58aa424e552bbfce54e4a1ee54dbbb7e526b877e51ddc48e4f6f498e4dc2e25e4c96788e489cd78e4878e96e47c33f1e476561ae450b798e44a7d93e417eb34e4108c8de405aaaae4007606e3ff9aa2e3fc01f5e3ebaa4be3e3d0e8e3ce1d9fe3983923e3832648e37b3132e36adc92e36989bae360aa87e350bf95e3307bc7e2f7e783e2f0a90be2deaea3e2d1712ae280166ce24f1968e244f8eee2147830e20ec016e20972c5e1fc56b8e1f1dd47e1ef1101e1c90688e1c14629e1b17413e1a947e6e1927f49e1897513e180d713e13eb3e4e12ae487e12aa555e127172fe119a0bee10d9781e10d8cb5e1090b08e0fda2fbe0ea546ae0d03b2ee0c7605be0c6b9a8e0c31914e0b52d4ee0a518f7e0a47747e08de2dae06a8b8ce065ffc2e05a4c52e05920d4e04f06c3e03f27c0e00ac63cdfee1379dfeb50cddfe8d88bdfd11c5fdfb88796dfb404b9dfa72b1fdfa52d16df9351abdf89d0a3df89c9a8df805608df4eb17bdf45b69ddf4310e3df3f1fbcdf3b6bc4df279c4fdf272bd1df26c5a5df21d501df1ec9b9df118de1df1105c5ded70d51ded02242decea646debb4561deba54aadeb30240deb1da18de926befde6fce76de6c92a3de61b40dde5efe33de1b580fddd80621ddd7be22ddc6f86eddb7fb19dd967604dd91696ddd819293dd6cc795dd648dffdd417319dd3b0b24dd14fac0dcf7f8a7dcf4b2ebdcd543b1dcb0a79ddcac0089dca1348fdc988f13dc8e9c86dc814c04dc339d9edc2ea807dc1d31e9dc06a394dc06141ddbf6fdfadbf60362dbf30b0bdbe97ededbca33eadbc1a03fdbb525aedbad1f83db9ac35bdb9610f9db7bb0e9db74c578db724e21db640e16db0fd78edad96f79daca0663dac70bbadabec6b5dabeafcddaaeb62fdaa8b1b2daa3c766da60b206da477bffd9fd59fdd9f40d18d9e243dad9ddd4fad9c050ffd9b5b97ed9a78807d99fcaacd9919786d9844ec1d9818b6cd97b19a6d9661170d96528cfd9431875d8eb8727d8e650d4d8bb8236d8b1281ad872f418d8706f60d85c3899d83807dfd82ec881d8115aa9d8081283d804364dd7eeeaaed7e47fe1d7ca536dd7c233fdd7a2172cd78b555ad7559ae1d75044aad73e3a9cd73be42ad72c4864d72be763d728c679d71a0407d7120a30d70a836dd6f46497d6e83f1ed6e7ce9ad6dca20ed6daf9ebd6a7f145d6982d7ad68b08cbd68aafe9d66fdeafd6628038d64af38cd649e374d646a7a1d6401f7ed622adbad6189a6bd611c73ed602ce8bd5fd3d1bd5e8e364d5e10fd2d5e067d9d5cb520ed5a19678d59e8063d588d934d5821888d57323d8d55b1a47d542ce5fd5427921d536fa0bd5305a7fd52847fbd5214075d5213927d4ff44b5d4fe9271d4f1653dd4f07b20d4e9509ad4e7bacfd4b38e80d4aaefcbd4a5f972d48117a9d47965f2d474204dd45c2af3d44f916bd4491760d4439901d42fd0c7d4199110d4198d56d3e803d5d3e2245dd3e0bb44d3d42f45d3d3cc2cd3c9c3a6d3c37d64d3b19895d399801ad35fca4ad33a8e92d3342b7bd32330f9d31580c7d314aeb4d2f683cad2f0c778d2ebb12fd2e5bb4dd2e3afddd2db6ad8d2cfcdd1d2c1cf57d2c06b89d2b83898d2b38f00d2b2cb5ad2b03e31d27d551fd2778eadd27769ebd24038cdd23fed52d219baf6d20e0049d20bfa3dd200bcb5d1f45df9d1f17804d1eca414d1df14f7d19cf102d19a29eed1982bb1d177af36d17533d8d16fc2cdd15dcab9d154d463d1249b25d12320b6d0fb8f7bd0edf4cfd0e27a52d0d8c60fd0d82659d0d7672fd0c38f7ad0c247fdd0bc71f7d0af66ffd0ad8ffed09eb9b6d08c59bfd086473cd084cd14d07cda01d052dc97d04008b2d029dac7d023aaebd01ca795d012b55ecff22d23cfe6068fcfcd1b56cf9fd748cf8a9259cf660962cf45ec39cf0cde8acf05f3eacef32dc8ceeeb813ceec3623cee083d0cede5ecfcedc3caacecc4484cea30a7ece93c8d6ce92cfc7ce8633d2ce76dffcce6dc95fce548df6ce4369e2ce412ce7ce353e8ece23df17ce220fe6cdedcd8dcde53555cdda95becdcce53dcda0cddbcd91a732cd89bf4ecd67e01fcd5bfebecd5b1c28cd56aac0cd55bf4ccd531540cd49d66ecd3de498cd2b94cdcd1f761acd0a6f7dccfa7b59ccf7616eccd9b9a8ccd78707ccd72ce2ccd72c53cc96761ecc8d44cccc7260d8cc6e47e0cc6d0177cc69d2cacc6719e4cc60b7abcc578242cc53fed7cc49bd23cc492e19cc3fc276cc3b2073cc363179cc22e4adcc1d5014cc01a8ffcbf81a37cbdaac40cbd2895fcbbe0500cbb74e23cbacfb12cb9e0ef8cb959d92cb8b1057cb7b3304cb7617d7cb75f050cb71e5bccb58e5bbcb4b56c8cb429f84cb31eb1ecb09ca85cb09582acb07bb0fcaff5477cae10c6fcac7bfa1cab9d288cab6d9c4cab1f504caa442fecaa121a2ca86cea2ca6177f3ca4854f3ca447c30ca2e3928ca2b2724ca289e60ca25412aca032781c9eacf1dc9e51b8ec9dd0323c9dbbfe2c9c69eccc99eb227c9947e90c9595362c9560625c94d4726c93f2bd0c92ee961c924a364c8f8f581c8e77878c8cce8c4c8c97242c8c9278bc8c25c48c8bcd960c8b9052dc89b5a13c89088cec88eb4c2c88aa0dcc864835fc85d8ee3c858d932c856b849c855ad1cc84a31c6c84559f9c841cc56c8366672c82e4013c82df4fdc824d540c8237acfc80d4e04c7fcef14c7efb938c7e571c9c7dab81ec7d6f234c7d52d18c7d12966c7be9028c7b687ebc7a6c83dc7938868c78c7d6ec77ff0fbc7777b1ac767a00ec7578754c75436c6c740488dc7195603c702e7cfc6f358a7c6e7da47c6df0ba4c6da157ec6d0a718c6cc3a6dc6c73632c6c278b9c6b4ab80c6a2d7f5c69b503ec67d5f6cc65a1a94c6445474c627712fc6244624c622b5f5c61dc8b7c619ecf3c60e78cdc603bde9c6023d1fc5f40390c5df510bc5de9d50c5c4fdd8c5c0283ac5bf8313c5a014f0c5841ff6c57bd851c5779a28c56e64f3c56e3179c5672c52c557cc2dc54d3522c546fe8ec544429bc543862fc53c5dcec52ad1ddc51c9f6ac515a6d0c5146ec4c50be6f0c4ed2828c4d5bb6ac4a1300ac467a60ac466044dc44ca847c44ca456c4468e41c43874a1c42b30b6c3eb26ffc3e751b6c3de1697c3b8de97c3b52e70c3b1effac3a83560c3a318d0c38ea413c3796bbdc37823f6c36b5fbfc3528579c3523428c34b643bc3405700c33f7478c325fed1c32426b6c3241497c317a4fbc30c0c1fc2fc6eeec2e917cdc2e35fe1c2d8aec2c2cf813ac2c4eb49c2af73ffc2a372c5c2a33853c2a01010c296d9abc2952b5fc28a78e2c27c001bc2790a6fc2767a36c2608bffc252f3d2c24fd41bc2329794c220573fc21e912ec2167c66c20f8013c1fd1554c1f73389c1b4f6aac1b0af9ec1a9897bc1a0476dc1999fabc18c694bc184076ec180030ec17d8c98c169c052c162aff4c154958fc1514073c12ed998c12519b5c1169f08c1133c9fc1024c88c0f6ddb2c0f15162c0f0e133c0eec129c0e3138ac0c2cbcec0bd67cbc0b99e45c0b48992c0b16db4c0a3c8a3c08ca8c8c07fc814c06659bbc0641ff7c063199dc0571cd6c03bddddc0314105c02d3d9dc02c298fc0284498c0222af8c01a72c6c004ded5bff41d7bbff23d11bfdef80ebfbe35e6bfa952f2bfa77a6dbf8b895bbf7a937bbf783246bf5d8249bf50676ebf43fcdebf2a7265beecd5bbbec7f71ebe9e034fbe61c28dbe4e4a06be3656efbe3525e6be23b73abe0eb780bdfe5b22bdf1710cbdeb3d58bde7c899bdde2896bddd37d8bdb9c6dfbda8e292bda5197bbd943779bd93815ebd8fedb3bd8e44d4bd6ff93abd6b9f30bd672404bd5f2c71bd58a081bd55e00cbd4cd9cebd447087bd3b36c4bcf39055bcd8f3f6bcd6bb27bccc2a2bbcba1a1bbcb02294bca15dccbca0e6b7bca0c164bc9dd914bc97bdaabc890726bc805e7cbc6c7928bc5d508dbc578ce9bc5275e2bc2cc45fbc123dfbbc09a8dfbc02553ebbf43abbbbef8256bbc19a36bbb8a661bbb11582bb956919bb949de5bb8f4db7bb64c648bb09ed46bb0257c3bb01c304bb01a3dabadb9a19bac68fb1bac607c7bac2bb04bac0b07fbab37dceba931e59ba7ad256ba707cfdba5f880fba508f34ba49f1caba46213aba357f2aba29698fba1b65c9ba1a726fba19bdcbba0c6718ba06eb39ba009a6fb9f3d56fb9bc150bb9b7b745b99d45ceb988acb2b9859aeeb984d98bb97f6f78b97752efb97668b5b9691f1eb965b860b95eb856b951e7c6b9204aedb90b654cb8fded8bb8f3a771b8f27ed8b8dacc63b8d9fe67b8d915d8b895a13fb88e044cb861ee60b85a04f9b83a3724b831f21fb82dc1bcb82672eeb8221ea9b816f2d0b81067dab80490cfb7f8ded1b7bb1a41b7b7ee03b7af66c9b7ad86d8b797ca58b7876b48b78297c6b77409e7b7524744b74bfa7cb745d29bb742a692b731b7c5b70ec373b6f7bc86b6f23432b6d019d3b6c92575b6a423d0b67c08bdb6525ff4b631f8bab62eada0b6212154b6203300b61b3cb3b6079c15b5f7acb0b5f4dd30b5deb66cb5c8469fb5ac91d6b59de65fb591e39bb57be8e9b566d97eb563fdfbb55c8095b54d2fceb52513d4b521efdeb4fe9e41b4fcde09b4f59819b4f35937b4edcdd4b4b461cdb4b054a3b49da1ddb48a83a0b4899104b4784425b4689cb0b4657d73b45e9a9bb45b01e5b43ccf68b422085cb41f19ffb41c6ff3b402edcdb3ff68afb3f7e040b3f7479eb3a34b41b38bc5d5b3726effb37180d1b36ae975b35dc327b35932ebb348a619b345b7c2b333afb8b330d636b31fe641b31af5bcb3129077b311cc77b30c8d30b3098772b304b824b2ee8823b2e26221b2d7f963b2b3f246b2b283afb2b1b4c4b2aa18d3b294b6e6b2946bdfb278269db26d3357b254da11b24f601fb2248104b213441eb20dc2abb20ac766b20134e9b1f26125b1e7a389b1da798cb1d60a1ab1b19dd6b193f712b18cb8c0b1887ee2b16f788cb16079f9b15aa914b150860bb126ed3ab10642f3b0f8f084b0f1d5d1b0e2d2a8b0b99491b07e9283b06939aeb04b3f18b023f1aeaffdbe45affc33a7afe98dabafd9c1b1afce8859afc8b164afb4e02eaf7f25a7af70491caf5c8913af35e370af35a434af26e996af105c8faf0c174eaef579eaaeefe0fcaeeecff0aed36285aeb9fb12aeb8c9ffaeae467daeaa4d2cae8f4132ae7ee9b3ae7b4512ae75bcf7ae6626c6ae6382eeae635b28ae5f8ad5ae5e0e0bae576d07ae3f029aae3ed667ae3de108ae3db367ae247173ae198115ae12cdb0ae10f910ae08b55bae013db6adc98e99adc593d8adc3039fadb2ded9ad9b9536ad7f069bad7df82dad77936cad6c0132ad66dc8dad44e413ad3110f2ad16e8bead0b8557aceaf649acc18a16acb3be5eaca6f3ddac644e13ac5e98c3ac3d6787ac35cc32ac136bd8ac0b6c90abfcb759abf95f3cabf684f1abf64368abe986b8abdbe53eabd7490bab978dc8ab969b62ab923c9aab8757bdab6b0d8dab672b6aab61c217ab4750d0ab36994dab245c7eab221300ab1e9475ab1d48acab1949baaafbee0aaafbb098aaf69ad3aaf23ce9aae2b370aadddaa8aad3c31eaac60d24aa9d802caa9cbc22aa9bacf9aa9a193caa8e0744aa7c5cadaa70ae45aa56bafaaa155218aa14c27eaa14beeeaa0b0facaa0a838daa07e41da9f21de3a9ef20e8a9e5744ba9e56511a9e2a693a9dcd1c7a9c5e3dca9b8a0a3a99d4147a993ecc2a98f750fa97f4a76a96ee1c6a96623d8a9579feda93f5063a93839c1a936a3e3a91a6179a9192ecea91904dda90aa433a8eb02e4a8e40ad5a8dfd719a8c676dda8b4a0eaa8a075d7a895b5dda8954a8ca88ae0a5a86da407a85aae80a84d6221a84d1b4ba83d68e7a81d8023a81507d8a803b0e3a7fded70a7f9fa0ca7f8dae2a7ee7468a7de8033a7dba103a7d5cd63a7d1a381a7bfb7d6a7bc5a84a79dc362a7981305a794a0a7a78075a2a75a6858a7581e30a7142969a6fd1a96a6f5cf61a6d966d2a6d105e3a6d0f48fa6a808dda6a380a0a6969c04a694d1d5a687a092a6843c21a657860ca638172ca61e64a3a610bd87a60030aca5f623a6a5dfa7c2a5d0c9e2a5c0c006a5b3e69da5acc6e7a590c10ca58d8435a55a271ca54df01ba52cddaca50ee2f7a4e2c74ba4d93d7ca4ba32daa4b4d55ba4ab49d9a4a369f2a49111e6a48108dba47738aea469b43ba456c900a4506c2ca416ce83a404cfa2a3dbb632a3d492bfa3c08402a3b7e2faa396cfd8a389448ca37b9591a373cc79a36993bfa3600c1fa3532f5ca32b78c5a3203ed7a31bb0e5a3195541a30a365ba2f82e02a2f6f981a2da2e17a2d43319a2d18f5fa2c5478ca2b530c2a2afdde3a2ae6594a2a2b075a2911e5fa279b129a2783097a276bacba2653161a25c348ba24e75a2a2482f4ba2481565a2431f0ca23e4cf4a23d90d7a2347b2da22e9a74a216c029a1fe3812a1e09046a1d7ec6ca1a4d7d2a18d2c77a18b3936a182ed4aa1712659a1692000a15bd944a1449feba1420650a13f89dca13bf7a1a13699aea12e173aa12620c2a11cf0b1a10150b2a0d368a4a0caedd6a0c9f522a0be773ea09f2ed4a06cb0e6a069bb01a0641388a061c796a04a727ea047b322a0400cf9a037c7f4a03279d1a030711ca0269049a02280bfa01cc8a5a00a05159fee4fc99fe9a5a09fe431c79fcc8dfa9fb967259fa6e8349f99dd099f929c949f82b6c39f6ba3689f69be809f68f95c9f3f72ce9f2e28849f16bf099efc46299ef60b079ee7fb859ee67a319ede352c9ed789669ec335dd9e982f339e79ceb59e6749629e61ec939e5e95919e5c78ba9e5386bb9e3483759e1c92db9dec770f9ddebb389ddc90bc9dd6e82e9daa49d19d868a1d9d71ded69d5da8539d3c285d9d2415509d06ac519cfb536d9cfaf4679ce3e9699cdaf0ad9cd819f89cd705ab9cb8de6e9cb3492f9caf423b9c9f9c319c9f790d9c9bc3479c7845089c7263e39c70b6419c6b26e49c52aafe9c478ce49c2ab03b9c2a6fbc9bf9d9f59bf6f7e99bf30e0f9bd5ef469bd3ada29bcb99c09bbb6e109baec44e9b919baa9b83f5df9b83c9b39b7bb57c9b7b26a09b54e8e39b4edc649b4c1ffd9b3ff8579b308d1d9b22827f9b0fecce9b03191d9afbbd1a9af2cb469ae19a689ac827de9ac6e5179ac13af39abdde4e9ab8c6db9ab5a3ba9aadc2829aad9b1f9aaaa7cd9aa7b4d39aa166179a9de2169a9a41b49a96a0849a8e4cf59a7c16aa9a7a783b9a74aca19a70c0e39a6eb2e49a597d829a55f28f9a53bd459a4c1f609a494f759a3808e29a328eb59a2a6a669a26ea719a0ae9149a04556699c4945f99bffc2199a8d41099950c9299928e95997620cb9964c02299537f9c994945a59940aeec993981e6990d8168990a5db398f46ce898e7780898e0f33998d37e259884da419842f0279838fbcd98386271982e3a6e982bce70982219a59812a932980ce8d897f6177497ea911d97e1a45097de5f3a97d61d5d97c496c597c3ba9e97bb2cc297a0e10a9799b65a9791063d978af3e99784fb7c976d4093975bd8bf9749d249974043959733528a97257b4196fe3d0796f54e6396ea7e5996e67d7696dfcc2096dec60396c227ff96ba5d4f96aa284396a705ec968553a19665657a96453b0a9630f6cd962b68b4961d8a279605c2ee95fca89095daae7095d519ca95d087b895b9e16695753ced955e383495576b3c953948b39537bd519523b4b39513de079500441094f51b0594f246b394f0c6b594e27e6794aeea66949affc9947a368994737f56946dfd6f9437141c941ead4e941a30479411eb4293ff351193ff143393fd7e5f93fae31593f8284793f6ebf393ebaf3293e1a87a93c0596293b2fdb893901e1693836f9c937d4bed937aae6c9364f11793632d83934abf6b9342c4239341c76c9333f65293324074932ca2e69316348c9305e8a892fc8ead92f09ee992ef0f7992d219cf92cc56a092b047f192acdf0992aca50892a5a249929b4ff192929691928247079263c007925ff615925107b1923ad9a3923035ef921d63e7920ec1e0920ea6c3920c344b91ea04d991dc03a991cfb74391cc2f7c91c213ac91b5596391ad914491ac3d4591aba7419193ee3991810cc69167ad87915f9e8a915e099c915bd75e9157c8239153bf3591468ed7911f838090fd808990edcfdc90df295890d6429890ccfe8b90c4a67b90acaf1d90863d67906aa0d79068c94390518200904e415c90412195901ea58290139fd09004bd108fffcfe18ff5d2598fe160b58fda3cb18fb8535b8fb735728fa868178f823b2e8f768e528f6bbef88f5647e88f52bb488f419eac8f2705ab8f205b3e8efda2f68ee90a358ed8a6478ec873e48ec4815a8ebf8e538eb3f5778ea63d198e99086e8e91ab128e9101258e7b121e8e7465028e678fcd8e60171f8e59a28a8e57c8fd8e510f378e4f83838e49f3378e387e7a8e1adee18e11497c8e0e36288dfa30d68df544da8df2b7c28de540398daa30738d8a6bc88d6cb1e38d6c30ad8d6b56e88d5caab08d4ba8728d2393438cfaf6c48cc440348cc41caa8cbf84b18cbcc9e88caac8268ca415c48ca0d8568c9c6a998c8607898c77e0d98c6c23cf8c663c548c5e39668c33fdf18c2d09d68c26a0458c17d3238c171f7b8c1093468c0fd7708c088f5e8c0822a78bff0fcb8be926208bd69cd78bbd4a5d8bb91ac98bb0d13d8bafefa38b9d1bc18b918f048b7ce9808b5f1eca8b5a2c998b58de728b4e76148b37a4a18b3717ba8b362f098b3080af8b1355ca8afb119d8af850c68aea2ac78ac9832c8ac719668ab893268aaaeb278a53f6a88a4b46318a3102568a2fe97b8a2f63178a2b4a968a19819e8a16b8c58a0646a58a00102f89ec0d2789c19aa589c14fa689965506899479d48972e1ef896ec537896e033789483b388933d2f7892e8c1489240ab3891c55878916536e8901438488fee79a88ec2a5a88bb6fc8889fc316889bc3ff889bab4d88980de3887db69688741383887197b0885e3b36883c04108823b8a488215210881f95d38815ab5b880fdaea87ef7b7587d9585f87b9bb2487ae444487a91b4287860ce2877a92588755f047874dab42874b511d8732abf3872a7435871f6f43871e5165871a07dc870b3f05870b05d68702ddfa87012db886f2024686f00d0386eb802486e7d35e86d14a3786b748fc86b6482286a7f2ad8697bd6b869775bb8695e8ad867134508667c268863c8679863b07b18628adfb861c6def86169e46860dc45c85f25c8e85d5c03e85b522a285ac250985a4ed00859c4003859bbec7858dba7f8565eb1785644c0e85569aa9854a66c3854154758526e153850e2fa084f9d11e84f0d20684da43b184d8fb4f84c693ca84bf943584abe90d846b3350845719288452d4c684328fac841f73cb840f66b384090b2d83fcb43383d9f32f83cc79b083c44f1a83ac82d4839be79083985ea7839427fa838e24b3835b1535834fcf88833a10f48308eef28300747382f12e9082d4117082c47b3f82bb62e282a77ef882a73bf282a59f6682a3a754829b2009827d4280827c231d8278c710826f9edd826f57e58267052f825203338251f535824d5092824b9473823bc4a28239e1a5822f05a782266a7f8223925a8210bee9820a0c8381e34fb081dd3cc681c986a881b0250281af9e2081af5c2a81ab44d681a004d381847cdf8181e903817e01138172308481722bab816dfca08148f1de8140b2b78125ad8a810e90e78100fc0e80ff4cb180f8626d80eb712780b72c2180b4d72480a871e380a01ec3809b428f8099d24f80858383808344c2807fed8c8068adba80683576806216ab803b331c802b3e07801affd78006d092800449c97fdeb5977fd2bd837fc990737fa3ca417f9bef017f6bdca27f4924d67f3d685a7f3793877f2365017f0776f17f07006e7ef7efdc7ef0542e7edb42b67ed5ff407ec714cb7ec6b7997eb954277e9adeca7e91b5537e8f475c7e8e01257e86469f7e807fbb7e6ffdab7e5dd6337e5813177e4e562f7e2ac6f27ddaef9f7dca8c577dc9b5ad7dc16bc97dbd0dc77d99b4367d97bd517d96c1667d9248107d8d520d7d859b517d6473f17d6261407d55c7ed7d33f16b7d12be7e7d0880fc7cf27f4e7ce78fcf7ce756247cd00f0a7ccc15a17cbfde777cabb62c7ca98c647c9a808f7c83df927c815cd77c5f5d567c49644a7c30d2f07c0316ae7be9fe387bd900e67bcd6d357bc99ec37bbeb44d7bb1e5ae7bb049837ba326997b9842857b952fb47b9090677b8eea647b8e2c4b7b836b437b736e927b72d2917b645a7c7b553f597b2d8ccd7b1e76057b1ae1047b19f7257b15185f7b0d7f047aefc4387ae7d3e37ae78ccd7adbdf1c7abd8bb87ab627c57aab24927aa919e37a9b737a7a7f9e647a7462447a6af7cf7a66fe0b7a6023fd7a5815b67a4f28ff7a4eda847a41e5b67a38c22c7a37e6ea7a277ab17a1923b07a01220f79f2d2f179dec98a79bca32d79ac9f0679ab62f47998b4d679890afe7986dd0f7979b5e579799563795fd201794ba1ba794a489f79330fe7792f0c6c792acae2790fcb9379093e8b78f9e31378f95d8d78db1eab78d8742578d40d6678c1821878aba63a78a93388789659b67890def6788de061787e8c47787c66467858fb33784e26b8781177c3780e702a780047ab77f506ff77bacfce77b48e9d77ad56b7777c8c27776f092e7767301f775c69e6775a3aad775951367752437d7743fc66773f5ae87727866377164e9a7715b32f7712e833770e2fec76fff59f76fd170776e8bb7c76e77cd976e3124076d4448976bb040876a143e5769161b4768537e87670a43a765c3586765966a6762c1883762b4e5c760f2e7d75f9ef7375f0500175eae23775dc30d775d63e6a75d3af7775c6d43c75c0fc2275b7a1db75b3f77575a5f6127597848c758b2f267582ff8e757a121d7579977a755aba427559e92075510921754657f7753fe67c753865647534f5c7752e01cb751d0fb8750819f674f97d4d74f78df274ecd37c74dd879c7493ea9b748ef7be748ad2d174849e9874738b26747255d3744715227441e86a743bdb0a743a7dc274368e5f742ce29e742c4851741896b67410034f7402e96e73f3ef6f73d79bf473d4f40173bcc5dc73b83af373b715d573ac408f73a3b3c1739d769f738f5f11738e939c738d44a2737504597372588e73643062735e3553733c04de73255f2472fff5f572f4f60272ebd21972dbde9872cd724172cafc0d72ca777c72bf8aa372b77a1372b1cce672aa5232729ebe0c7285918372676acc720f045a720db4d87207cef771ffd5a171e2721671dad5d071bcca7b71bc454471b512ed71ae7e8c71a770f571920bf4718d96e97183bda6717b73937175f6fb7174e5a771720cd7716fe99c7164b8937152ba6471386a24713859447130626c7125b6b8712267f0712060b07108b4c670f4a54970f3f41670de65e470dac35670c483a570bf9f5570bb44d57077fe6a70534fd8703d2063703cca3b702cc16770200a737012b2d5700dbb206fed8e5b6fec506d6fe88f846fe28dc06fdc36d06fd4eaba6fc9e9e06f9cb83d6f9625a76f91044b6f8cfea36f81308e6f433e3f6f40ee176f340c6d6f2baae16f2900d56f25be386f23180f6f0a80f46f055ec36f02fd076ed604e66ecb3cd46eaaa11a6e9923f06e94ce9a6e8f4f026e53e1b96e51947f6e36ea256e2633336e16e6476e12255f6e0d37936df8f3b76def32eb6de607c06ddb8e6c6d7da5b66d7369096d714d606d642db16d57e6536d2103ec6d03ddc56cfc1cec6cf237ff6cea3cc46ce3c17d6cde83066cdbbdb66cc9dd4f6cc8f7ac6cbfc7036cb38c076cb22ab46ca678016c9006226c8b2c706c71c1166c5621256c4e2bb86c4da0246c3049f46c1f443b6c0ecca96bf797ee6bdd872e6bd969ff6bd4063f6bc63ef26bbfbda26bb66f9c6bb1bcbf6b931adb6b8e7abe6b7463df6b6dd2356b69740f6b3780076b3525526b2d7b4f6b229e206b1281c56aff45146af9219e6af79fc66adbfdfc6ac56c416aa06cc86a9981ce6a5eff506a40188b6a34e8776a3228b06a2cbd216a1ed24069e43e7c69db7be669d6965269c5f74469b8343569b26e4b69a7809169a0321a699fc475699bca816996e7ee699484e16984bbc8697d29fc6972f2e36967d88369650230695eaab2694a13b069479ca06926a237691a34396918bfcf69184d2969161336691463d169127f2268f8605a68f819fb68f2d2cf68990040688f9878687630a0686100bb684a05ed683e104d683973ab68346cb7682e562b680a1f9e6802f29a67f6dfdd67f545df67ec9d6267e8700d67e47aed67d14f7267bb8a5d679d42576780c1546770a74d677088af67626561675e96ac67551b19674a84926733e07567319029672aa01c672952586716282c6710cf726700e4bd66eef1fc66e02f9e66df73c166d947ae66d1301b66c559cd66be30dc66b1ba9e66b08cd666a288b36694ac8a668f5368667f16d566718d8f666549b466640460665a64086631021c660d90866606377c65f9e46465f234e365f0928865ee23d765d0ba4165cd1c9b65ca11bb65b54c5865a9d71c6569802b6562bb99655e0f19655b795c654e032f653de365653a7fdb653122cd651ed48e651c3e3a650ca97a64fc986a64fa4ca264f0d2ed64e0fcd064deff9764d861f964d38e7664c7253064c3227364bf6ec3649f7864645c6b0d645b7a6a64399f5264385e7b642f4504641ec8596417a57f6411d3d763fe961863fe495d63e8e1a763e4630263cab60863ca830e63c889a163a344d7639b138b6383af2663812c89637eb75b63743cbd637425bd63701d6e635ada1a635943c363535029634e59d0634602c2633a987063342dd1633254e36319a3ce62f6720d62dd576462dd293b62d4b44862cf2b9e62b291f3629cbb5d628048e06264075c6257822e6243f79d623fb3af622acb61621edc1e621eae8c620d4d8e62018ffc61fed41f61f9619361f3a29861f075ad61ebbe3661cb915761bcd63d61a8caf1619b6cae618923246186e66b616870d6615e3d316159cb0061570fff61301e5361206ac3611883b2610ab6c56107a3de6106f94361055c596102ddd861018c3760e27e6360d2755860ccba9160acaaab60943fe46087bc8e607da4de60783b19606cb6a960652423606293ea6037e5ea6027a341600b59895fffb8c65ffa04205ff939135fd639a45fc0148f5fbc08815fb9fc525fab3c6a5f9cff295f7500ed5f6befd85f69cd1f5f6298345f5ac5565f2b58f45f1e53f05f1d56e85f109e3b5f0f91d15f02657b5ef5ebd15ee3d4845ecb5aa55eca5dff5ebde4245ead933c5eaa5a935ea625fe5e9cc1f65e90b32c5e8db03a5e89c75b5e743ff85e6ea4f85e6b60a65e5f23ed5e50a60c5e42a9bf5e2a305f5e14ef915e05be975df60bb35df467565dd1bbd65dc30c055d945d0a5d8e42375d8a4ff85d77c2ad5d6843955d539e495d4dd0ae5d3b6a565d38017e5d300ad55d29c1da5d28182d5d1e0c005d1da70e5d13dcae5d0d56975ceab2615cd6d5de5cc65a555cb264f85cab14155c9221355c893f825c68ecd95c560d895c557bb35c482e995c46b24e5c4053cd5c2e26bf5c16e24f5c09412f5bfbf1e05beb49865be442ec5be1d5895bdbb6cd5bbf71cb5bbee84f5ba32bb95b9652f35b8aa7a65b7fe7655b4790fd5b4627d75b44f8235b35a52a5b16a83e5b130bf55b03c1d75afcb58c5af6dbc15af636825ae668cb5adab4d95ad9c13a5acb5a255ac5d80e5ac536765ab97edb5aa9e3515a9e4eb45a9b68ec5a997e8d5a9739355a8eabaf5a86855f5a803cfd5a7f81f45a70ae915a53fdc05a51e82c5a3d3bc15a2e33c55a1ca7e35a06f6785a041fd259fdfb9a59f5634f59f1dc8f59d77aad59ca8aab59ca319059ab2e4d599d6478599bae5d5997a23559915d87599044f95965817b5964f0e7595f59cf595b38a35932e88b5921ca595918798858f32cec58bc936158b65ce8587f3d6b587f380d586c962358620ce8584df786584473ff584189f558414ec55825e0485825d836582585c557f9118a57e3571c57ce27f057c4e7b957aaf2c55794f3a9578f4e81578085c0577e7f905735c77d5730c63c571b33945711a1f556f4ba6a56d2125e56cdf28d56cc4d8056c9473756c5643656c4daae56bfed88569312c456813af5567ae0f8566845c7565f4de2563de40d56326f215621620f561d1fba5614f6cd5605b17b55fd607455b72a4655b5869855b05de55591ddc0558ed32d5578f7045572a7dd556902bc5561717355312020552a33cf5522c48d5519ca785504165254f5ad5554bbc4d4548f7940548e2f4f5469cffe5466b31b5444e9c354277dc4542141065407924c53ce08d453cd41ca53cba1fc53c25e8f53a65d4e538a3f2553859f66537f47cc5375046d5366c8735357f7cf53543e735351049a5349ce2b530255e752fad6a552e81a3c52d1f47352d0fe5252c8eeea52b5c89752aa2f9352a3932b529ad048528fbcb652787f5652570f1d5247d8cb522fd382522e9a465222f2dd520db51c520c6488520b33b3520889a75202a30c51d8f43251cf1e9d51c518ba51b4bc7f51ac777a51a255b2519cc6595191782b518aeabc5178da425155b67b514ed93b5149f1dd51429133512ff14651226748511f8fd5511cedb2511b3c19510f49725108be0b510029a850fc23c150f0c64950e40f9c50ceca9950ce7bd550b34a5a50a682035086ca78507bc8fe5060cf9450340b9e5027ede550131ca8500a2e584ff60e1e4fe89f7c4fc3839c4fa932fb4fa0e7564f93a2fe4f7ba8fa4f7a62604f6c122b4f629a5d4f6253d14f3695644f286d524f22e97f4f2002ec4f160d294f13e3894f0f51954f0c74cc4f08c6414ee09af04eddda974edcb9044eccc2754ecc3a6a4e89e9684e82f4424e60630e4e5a88304e41ee9c4e2fbde74e180f474e0944744e01c1ef4df742af4df121734de732ee4de4ba464dbd42c54db054284d9b30724d8cc1f34d8675a54d6fd2864d3edc374d32ecc04d2fc63d4d16c1154d0e53924d064b304d02c9f14d01c83a4cfbba434cf64efd4cde01754cab63bc4c936c6e4c893efe4c795b3c4c5a0d0a4c4d79d94c476c964c338f294c2f954f4c2f07cc4c1fa7b34c1e5b5f4c0ef13a4c0786994c0003964bfb670d4beab7314bcb76d44bcb43c84bb31dd94bac2e304ba9e3034ba11b2e4b9f309e4b8a87ca4b73ff934b62eea14b4123564b3c6f4e4b226f674b073e1b4afa33e84aeae07c4ae79ccb4ae2f01f4ade48b44addb1124adb2e8a4aa200824a9c2d004a9342114a8e3aa14a62fe244a402e624a00693349f6923f49f4b6e349d76b0149d5930d49cbaf5549a0a12049868c7849720573496dcd86496521ca496130a149576f1849389fa049183890491770db4913048348f9ab0248f27d1948e1d81b48db821d48d7b4e048bdc0dd48bbbfb748baa7d6488ced35486ffa314868ce8448315d124829180d480e18be480010d147f74d3247f4ea1947f4e58147f1144847ea4c6647e7d37547e3d9ca47b3ff6247a894b247a3832f479ca8fc4776826a476c04f0476966e54747f22b47369eed4732b14c4728171d471b394247135d8446c8002b46c4100246c07bee46ba98e446a68d8b4681a9e9464b2aa24645c2494643ddfa462f4f654625d38e461d66bb46159e544607726245fdfb8345f0b8b545ee112045dbf85745da682545d2232045b723d145a0f0484599130d458edcf6458405694573e49745469473453da84a452eed69452be8234524d8d044f38b1244e26f4244db326644c1cca944bc01ad44a9eff9445f33c6445aa9074458c7d344511ce0444c7318443aff824435c9b9441f2c37441f08c944180b3043cedea143cda95d43bd9a2443851d314382ebc343769bd04372f9aa4369a1664354caa943529a354350642043425e844326af39431e39c14311894c43060e964305562042fe45e642ee67c842ee536d42cccb5a42c9b5ff428f83a6428b91cd427f2405426437064264263d42614b01425a45014221afbe41eee2c341eaf2d741cae12841c72ec94195c0db4183deae41747f6741478a104134da4f412bf6d64120b2ba410e27244106967440fd228c40eac34c40ea119640e83e0f40dc8b2140cce16240bc02e640abacaa409e99ad409cbd8e409bb1884094bcd4408d28c3407fb6cf407dc1534079a60e407036fb404dfe1d404dd4694046d51540349ce0402fdf25401ee9c93ff6d3263ff1f8ab3fc9caf43fc939123fa886483f94116e3f873daf3f764b953f6439e93f4f19673f4ddf973f3bc3963f3b572a3f2ce9c13f24086b3f1bcaf73f0dee913ef5d1533ea1ee0b3e9a2e063e9a29843e93c9ec3e6c0db23e59eac43e5683853e3c27663e321db43e2013e43e1e35473e1c7e6c3dfb3a353dfb1d8e3dedc65d3dd7041d3dd5bf543dc9e7013dc4511c3db513f53db12c053da6eda03da15cca3d79837b3d73dda93d6f21443d5b1c693d1f56a83d0a2f803cf64a753cb672213cab4c2e3c97d42f3c940f373c848cf03c7ee14b3c7c5e393c5ce63a3c47726d3c3843483c34be053c241bb73c23e5583bf0852a3be8f1343be250d63bc9e43a3bc781153bc2b4a63bba9c2d3bb80d2a3bb5d5293b9051663b8fb43d3b8cef603b7336293b6b2e563b55f84c3b4a3ca13b4292343b3f36323b2caf333b273d983b2362a43b1e9eb83ae566d03ae47b523ad614f93acd82883abe28f83ab861dd3a87dcfb3a80db293a77ef6e3a5f7d423a5372ee3a4540863a08a6663a0747d83a05365339f0013039e8751a39e7bc2b39e544f439dc174839ccdf2839ccbcdc39c27ba839c110c539ba87a639a90e4e39a787c4399a8c353999903d399019db3987793a39848a703973d2cc397396b739642afb394a84763944f290393e0e5f3935c71b392ec52d391cf7443908086e38f7dadb38f20d4438cb3f4a38ad54a738ab868d383db6d63832fbd238090cf83804cb7937f11ffa37eb79b737e477ac37dc71ee37dc345337cf8ed437b57fc637b02a7837a591163797138d37920798378caa6b377f872e377e74be377c57bf375b886f375a9d5e36faf46036e11d8636d62fa536c832d336b3813336ac92cb3690722e368d6a7c36728c62366d9609365cfdb13639bdcb36224c9a360a4bf4360469243602e5ca3602c8b635f8877635e418f535c1906635ba0801359a2b0d35796ebd35418fe135300811352c54af34f38fc234f1f89d34eed2a034ecf51434eacd9034dcf7a534dc3cd534c313b034c2ff6634c2690a34ac33b034a294cb34a049b23482030d347d9e78347b429a3471beb13465ac85344b466c344a35eb343676fa341e7baf34177a12340a2cc33405edd53401498433ec01ae33c6a4bb33b10f77338c235433856e6f337f8a9e336775f0335dccb2334282cc333baa7f331adbbe330926f93301db2032f8632932f68dec32c954f532bbe53332a8d22532a2cc1a329d85473291c7a2328f861f328a6568327a667b3279197332616a503248570b323088f2321976e73210ebb93202671031f5434a31f382af31c7202731bbb69431acad0f31a743d731a653cb31970d4f317607db317217b5316a6fb73160086f3155698f3142fce5313e3ff9313bcfd63134efb33118e3363106c94331008c2030fceb6230ed65c0306a6d70306503b4304d0a1a3042447a3037283930339994302c58f930012b032fe0cb8e2fd677982fc6e5cd2fc6b1b12fbc8f782fa010f52f851d832f6ae5782f64e1d82f4f9f252f3c18a22f39c9192f1933592f15456f2f12df272f0abc1c2f02c3722eedde682edc92402ec717ff2ec24b6b2eb9215b2eb4f34f2ea5b02f2ea327f92e9f239e2e94e7132e88a4ca2e7b55c72e7771ef2e650fee2e5912812e54e1632e2a49472e191aa42df4648c2defd1212de22fa52ddbf4192dda01fa2dc656652dbfa0912daf29482daa36162d8d6ab52d89d6a12d6454e02d601dc22d4b912c2d42ec9e2d0fea692cc5be4f2cbbf0042ca9c0ce2ca188cf2c8938932c6b9b0b2c6356a02c5248ed2c5212612c2eb89e2c285b9c2c165edf2c121ba02c0edcde2c021d942bfd14d22bf5d69e2beb23162bd4c08a2bced5922bb5dc372bacfb292b903bc32b7419092b66b2e22b5f65222b40a7222b3de5752b3bb0c92b3163eb2b1b8b602b0bfe132b09c3d82afa3f0b2af8b6252aeccf412aeca1ed2ae8dbca2aded7d22adc79322ad3424c2acc961d2aa799402aa3a3b72a72f0742a5d83262a5455902a4609392a43454e2a2f46cf2a25123c2a225ddd2a1e255c2a020f0229f1dc5629f19a8129e2e9fb29de655829d7bda129afc41829a4b7c6299186c9298f2424297a7189296e9277295eb9d529548a5d294e03652942862f29372eb029208a54290572b328f8112f28ed94d828e0967328d7f42d28c7066828bea3fd28a34a1e287828512876e6d428687df72866686c284e81bc282ab46c2813839f27ec506127cc0c5427c8dfd527c6df9e27bf201527bae08c27ab1a1527aa9c2527a310e2279b436f278156212760cde6275df776275111362724fee02707a70026f054da26ebd46526e1a44726d4aa2526d3417526ce800f26b2d31d2673437d264b82b42643a470263a9ca42625f1ab260f77d425fd44d225e00ad225db952925cc3fb825c8434125b9d6cc2597c1b925902dfd2567b03625677fb32563eb9f25405ae725253a7f25225c5a2508cbad24e866cd24e675d124b0b46424a0aceb24a05ed0248b8b6e248aaf5a2482026124691c1c2467edd6244627ca242d5c7d23f8cc1423f75f3623ebc67d23e7eb0023d38a3323d35de823bd1b6b23bbaafe239df20c23987f912389e2f023754acb236d3e5e236ca4f223657bc22363cc8c232fcb482322fc2322f356a722eda7cb229b9494229687b4229650442290dbc822846a512283c8052279c0e622770f62227442cb226a276b22658d112265175a226218362260a214224f72dc224bd126223b0f54223050282210fc6c21fb06a421ed65b321e22fc121df50c721db7d8521d5d7ac21c5371d21bfcf2121b42548219f6fac219bcd1b21795bc6211fd6cd211fba52210dff10210bdafe210b8ceb20f27aef20f10fbd20e26e5e20dcd1ad20c8438920b866d720ae9d7420a668bd2087e742208189f5207cc883206f4080204baa69203c023f202c6c3b2027c93a202036a12017b69f1fff21ce1ff99f661fd762701fd2b31b1fcd2a6b1fb1db841fa57b9b1fa3ec161f9b27aa1f7827361f63c2401f3b98cc1f394a861f36283f1f2cb32f1f27949f1f2170241f1228111f054aac1f035ec71f0224d81ef2aa961ee585911ed87ccb1ecc30a61ea6448c1e98ce811e988c521e8a73c71e80daa91e7cd9391e595f461e5409671e4e64891e48392f1e42b9a01e3831b51e1b63da1e155baa1dd6bdf11dcad0ab1d5ca5d71d5460d21d3961831d37d65c1d1661ad1cfd246c1cf1ea271cc185701cb8e3291cadc9d11ca31ff21c9da5381c95bedc1c8ad57f1c8847901c79cfa41c791e0c1c6c3ef41c5bdcbd1c4974cb1c48d7da1c1eadb61c03af5d1c01e96c1be98bac1bd2adf11bc0b3201bb6e54c1b9d430a1b94e19c1b9496471b86a48e1b77aeaf1b7799a91b7637c01b6a311a1b63fcf21b61ccb41b5a6a871b574f3a1b511c531b2d96d11b2d54f71b204a801b1f8b441ae742141ad2a8dc1ab6d7f51aaef7c31aa1ea9d1a93b3851a75c2ad1a5e11ab1a5d52841a4b83771a3eac001a369b8b1a364c921a2f358f1a0fefd719fc335d19efa30019e2bad119e27dd319c2032719b5b87719abf29519988ca7197ecf2419798d6d197984aa196a485e1965d887195f298819507430194c74721949dd971944086419238595191a31901903919018fca70818f4620318e27e5d18de4f5c18d962b418d6600a18d6589e18d06d4518ae348818a04865188c17c81883d8f518832c321877f5e918559b951847bf361833ca6a1820dabd180b5da417dbf0a417d023f617cad3b217bb912f17b6da9217977ca81795ce4c178ae3d6177e6da817645f00176366a0175c42771723ff3017103d3d170b2bf816f1d00716f11d8416f0ad0e16af277316a90ccb16a38e581689ee9e167833051671f400164be8651647d0a416392ae91637a695162f16a7160d0de0160276fc15e8b1ed15da83e015da5d2615d9374815ca73b515c53e1715c2c8ab15bb035915b9c8fa15a511911591f8e5158cd2181564014915462ae41544bf23153d0b86153451bc152eb509152aa5a7151a71e7151951b515190bc81517d1431515a6281504645d150367eb14f5944f14efe54814b262ff14a6dfbc14a1945a149c4da4148f0e68147d21051461c821144e35b9141d051f1416e33c140f6369140ca39f1402eaa713fb4a0313f3b21513ec1d9b13e97ee713bd05cd13b13a6a13a8ea3013a2ec9a13a11cc1139d8f421388ff08137b37cd1379baee13777fd813682c3b1356dbc3135603db1344225413357ba01326065b130c320412e2f74d12dbadde12d49dc712d2443812a957df125fa4da125827f3124f5616124f28a41228ca091215eb26120760ea11fbbb9211f7752e11d645aa11c9ef9211b530ca11975c9e1174684c117036d31140cf1b112dc938112a7166111bcdef110f63ec1102a43e10eac53410de289210c48fc010bd1ed310a89245106e1279106ba0c3106a8046104419241041958b103fbaaf103eeca4103dc9d61022183e101ad584100a6c79100133c60ffcb2d70ffb6fb70ffa229e0fc0b34e0fbff4880fbf69140faa234d0f91089a0f78e69a0f6ca4d10f34a3230f24383d0f06f1d30f0526450f02e5960ee2e6df0edc74b90edc3c290ebc69e80eb6e2ea0e9adb470e9339ec0e81b6b50e719f570e4b5a710e4a10130e3bb4990e2752290de65d2f0de4ebc40ddba9af0da47aca0da211200d8c59120d859f190d7d82900d5b2dd20d5208920d3a8c040d3685250d304f830d2f59170d1e38950d1c68bf0d16fda60d13118a0d1136120d0b80df0d0a0d5f0d029c250d001f390cf92d3f0cf7b5eb0cf1e6410cf178770cebf9150cdd7ce90cc38c710cc2917e0cbbcf200cb8de480cad4ed60c9eac010c952ee90c82eebb0c822fb30c63833f0c5fcd4b0c540ba50c32fdb70c197ae00c0afcfd0bfe0fc10bfaca100bf615740bf5e1100bf4ec830bcfc1060bc354330bb127980b8558ef0b8254520b7e19040b577aaa0b3e82640b3ad8710b2348500b1480980b01cca80ad18e4c0acc52980ab7985e0aa4a5980a9298510a733b750a1bcef00a1a74b30a08505e09fde7e209dda99509c861d709c0fda4099a8fce0990eb440978260e096f471e0966037f095fe267095952da0952ac070945b09909446f3b092d8136092204ef090ccfbd0902383408eb826808de0c6c08dd859f08cac84b08c7400008bc69f008b52e2d08ac40910894a199086931b60860e6dc0852fb50083e7390083e3c10083af4fd08248914081e866e0816c6c1080cde7e080c3647080b471c0806c19e08035c4207dd384507dd0df507dafc3207d3430607c1f08f07bf000507b74cd807a90de207a1ef48078e74430778b5450774793e077017db075719ec072ddc7206e47a0e06dcdb9706dc04ed06ced57b06cd04e806a9a02306a864b20683a57d06754f1906564bef063288f806250dbe062154d50613a158060bbce805ddca6a05c7e34005c639f405c5b40705bebe8d059af202059a9d16059a26b30599c7d8058b2deb0588425305717fec054e8b9a054b355305454bdb0536d285052c73c8051da9dd050c145304fd9c0304eb640f04e7673d04c48fe304af185c04a3dec004659fe20402137803f9dc0d03f7edf503b659ff03a8f3f903860ad303845b460359371e0353441d034922100346a0a003304fcb0321ccad03056eb10301adc802fc881b02f5b3d102ee5b1b02e9abdf02e929af02d398be02ce3f7a02ccc89a02cbcd8802a5f71c0298953b02705d4b0235ef7102344c7e0222d388021ac412020602fd0201eb7801d61a3301cae14701c6be4d01ba13d501a3b69201a2c26701a0185b01741fb60133a654012f4300012ca64e012c180a0113ba9c01131e1900f6dcd200e818dc00e74d5000dceabc00cc74f900ca551400b4103800ad91b900ac158400a7e7a8009d938f0086fa580083e4ee0042c8410033652a002587d000173061000a064c000939f900036d70
  | 7 => 0xffeaf7ddffd031e8ff8603f3fed7e61ffe94b4a0fe788926fe71c04efe6e99b5fe629588fe4c96d1fe193164fd553cdbfd007b49fcd2cdfefcb245c3fc4d89bcfc4941cafc262202fbb35765fb8ef994fb5ad2adfacf4ad3fa9899edfa3ff6a3f9c48827f9ba93f9f9997348f9979fa7f9655549f9395e85f9297562f8de745ef8d62f59f8bb300af88556c8f7e6322bf7aa46e6f79f42fff796fdfaf77bfeabf6fd9dbbf6df3345f6d2eadaf6ba3038f622ed86f61789f2f60f44edf6071d81f5f63604f5f4459ef5e6185ef5d9eb48f593b97bf4e71932f4da9047f4cb7487f470bbd8f4481ff9f430030ff40d7e49f40c006ef3fdb107f3e643eaf3914b44f38404c3f37ea528f37ab205f370c309f36811bff338a919f2f0d1b0f2e49f48f2cec948f2bacb08f28d7391f282dc2ef230f5faf2015b89f1f977baf16918a3f15e8613f1204a1ef1123d6bf10b47f1f0f265b6f0f1c49bf0dee382f0dace39f0be5b47f086e9f7f086d28ef079113ff071beadf0561cedf0323786f02362e1f0006fa0efd6cd06efa0d62eef989129ef7d91daef6a0b8eeee43182eedb9b14eeb57760ee66ffccee4a885eedc6a97dedad2985eda3b52beda2b43ded954caaed80ec03ed78a6feed5da7afed5c7875ed07e1e1ecae64d9eca18ba8ec9d9c76eba06313eb88eba5eb75627feb5e6b17eb5aa41eeb1a662ceaf264dfeacad611eaaa769ceaa58208ea8b79b0ea7545b7ea514e39ea1333eae9fb0ae9e9e87256e9d6b20ae9b533f2e9a45973e9822193e976178be9727893e922bd8fe8f357cae8dd5070e8d27ab4e89e3746e86937d8e842be58e7e7d776e7db20bee7aa92d4e7a84fd3e7680f43e75f05e7e6e86885e6e5c4b1e6d36d9fe6c4463de6beece6e6623a1ae5f92d79e5d74cdae5c3ea19e57c2651e573e14ce56c05a3e558e1fde52df2c6e50cf05ce4cbba10e4c5da86e46bc877e417eb34e40c8524e3975affe3709ccde36989bae35ffe46e334b91ce32fbb73e2f47b2ae2848b9ae2147830e1ab4f55e140141be134c321e119a0bee10717ffe0cdb502e0ae424fe095eac6e08de2dae005ef6adfd65b0cdfbd4541dfad0a14df6f10f0df609916df5aeb71df4eb17bdf3a6336df0629cddecea7eddeba54aadeae3f75de8a77f1de74d7a8de6c92a3de544f6dde519354de4c0a68de310b19de09e5cadde757e3ddd80621ddc82bacddc6f86eddbfe6a7dda4e758dd894f5cdd40aeebdd1353a5dcc114d4dcbf90b7dc694e24dc48c5e9dc42b16cdc3f3f61dc339d9edc1fbd1adbf30b0bdbcd9b9adbbca228dbad1f83dba75657db8d45bcdb801643db5c9da3db54589edb39a951db39594fdb31644cdb1a0f1bdb1664fddb00eaa2daf05c9adad96f79dac70bbadaaf9e9ddaaf264eda6824f8d9d0f49cd9c66659d9b12b3bd9adf9fbd9a5de1ed989a025d96ff4efd951141fd950fb8cd94c36e1d93b4e69d92e1fcdd919ba5dd9071b0ad8e84053d8e06bebd8cf0c63d8ae8428d8798d84d8706f60d867f7d8d840dd71d829722ed8226067d7e83be2d7c75944d7a6d109d7a30b48d78ebb93d770a41fd75044aad732031fd728c679d71aad48d7166c25d6ae2c54d68b3802d6795704d650d05fd64f8a34d630da8ad5f70005d5c88b9dd5b9c62bd5b703c9d5b6d25ed5a10d6cd5993df0d593de0cd550b9f4d542ce5fd53be939d53a25a5d5305a7fd50d1a2fd4fe9271d4ed68a3d4c7d127d4af1f3fd4aaefcbd4a5f972d4a5c8d4d48eae39d48c2aedd48117a9d46b7bc1d434d0ead3f48ebad3d42f45d3b26c98d3b19895d3a8a172d36ae65bd35fca4ad32330f9d2dc0744d2a18c26d2888d13d27e97d4d269bdc6d269b827d251d88cd24038cdd233ffc0d2137785d2096cdbd200bcb5d1f886bad1eedbb3d1ec144ed1b2be6ad1a2794ad1a15320d19a3445d18753c4d17f34f6d171881ed154d463d13c9606d0c38f7ad09eb9b6d06db426d049cdfcd01347fccf96efc6cf92d43fcf723ba5cf519df3cf2a59a8cf1bc5bbcf0c181dcef8d169ceeff26acedc3caacecf6923ceccb9f4ce7b2160ce6dc95fce511d63ce349a90ce3169f6ce141255ce0aef88cdedcd8dcda0cddbcd87ee94cd4bf442cd3bb8d4cd2b94cdcd17c0e3cd0a6f7dccf7616eccf407fbccd72ce2cc8d44cccc7cb3f3cc61aa32cc43a718cc313338cc0ee5e8cbfcae05cbe2ee5fcbda6c43cba3dbc0cb1c608bcb1bcea9caf96c39caf4fae6cac51ac5ca9b3ae4ca9666e1ca31f776ca289e60ca032781c9dd0323c9dbbfe2c9d29bb8c930cee1c91381d7c8e767cdc8b07b00c88f0cd3c845084ac82df4fdc819c6d3c80a57cac78e0e8dc7590d29c74cd841c734c541c6f358a7c6f042eec6d1c542c6cf4a1dc68d3931c644a599c6244624c6241d5ec603bde9c5ad68a4c597f99dc578af62c5779a28c561a162c55f1e0bc552ef40c505a9cbc4f87b11c49c8d17c488d93ec47f31bdc47c04dcc465ac3fc452aa0fc43874a1c42c6d86c41f5d80c3efe11bc32c6b94c325fed1c31708f7c30c0c1fc3097742c2e917cdc2a33853c29cce13c27c001bc2767a36c2707bdfc2682fbcc241bf59c1845312c1623c32c1615ec0c13db9a1c11d3166c0f6ddb2c0f074bcc0c15201c0a88703c09567cac0910da5c086bfe4c07ce3e8c06659bbc06637a9c0458998c0314105c025015dbff3dbd1bfef4c27bfe60fe1bfdf87bcbfda13e8bf98dd9cbf6955a4bf250506bf1c46ccbeecd5bbbe9e034fbe841df9be6ae08abe3e0cfabe257f9cbe028b4abdfe5b22bdf34287bde7c899bde19c97bde07aa7bdddd2e7bda5197bbd965b38bd6e85dfbd51af26bd4b918dbd447087bd3ce465bd2d4f93bd251eddbd0a5b41bd0496a2bcfa353dbccc2a2bbca0c164bc8d605ebc805e7cbc7872e1bc276905bc0fba4ebc09a8dfbbef3213bbeb431fbbbcb77abbb6f857bbb07171bb949de5bb630e52bb40dac5bb19bb2abb01c304baf7e18abae6211dbae0db6fbad2a20fbad17a30bac32ccbba9b31cbba931e59ba7ad256ba4889a1ba23e8cbba1ed729ba0ce4d8b9e9f086b9b03a7ab979949ab972473bb951e7c6b9049095b9013c16b8f78049b8d48bf7b89b66ffb8781e36b7ced480b7ca2eb9b76ae8d3b7086b3db6f7bc86b5d08104b59de65fb54d2fceb54afea8b513b8acb4f35937b4d44a3bb48f6db1b46b5b43b454d87eb44e5007b44dbbf3b41c6ff3b3c14658b3b46186b3908da5b37a7e66b3732b3ab37180d1b311cc77b310745db30c8d30b309faefb3018426b29b656fb2248104b1da798cb1d83870b1b551a6b1ad0ca1b1a270bcb1920d52b18a136ab179cb19b170cf8db15051edb1504752b13885afb12bfcc4b10d2fdeb0c447adb0c42391b0c10de5b0bf76e4b0757bfdb052c07faffa2994afa9c822af8d3ab9af85164eaf70491caf3d5bf0af25d0aeaec892ecae8af44eae7ee9b3ae74552bae589588ae35a136ae090ceeadfd5d41adb24893ad92a6e6ad72ee1dad4638f6ad40d9dfad1efc18ad120597ad06e057acba14e9ac894e57ac8153e1ac3d6787ac0f8661abfcb759abf431f0abd40120abcbbc1babc9fd91abb8ec54abb0bcccab9b5b56ab2ba240ab07d342aad2d88baaca9386aaaf9437aa7fc39ea9fe9602a9f21de3a9d3e6fea9c8779ca9c5e3dca9bce2b4a9918c90a98f750fa9318a6fa90d4600a8fa4029a8d6ceeba8ce89e6a8c74f07a8b38a97a884530ba85aae80a84d1b4ba7cd5bdca79dc362a786a97da7809884a75a6858a7258fd1a6cb4567a6c13aafa6b8a6daa69a84bba6923fb6a6774067a63eea4da62e35dba62e0bf0a624673ca61e6212a611c02da5923e51a57479bea566bf52a52d0d46a52682bca49e712fa48efb37a458b42ba456c900a4356fd7a4285d9ca4255a27a4063f18a3d492bfa3c08402a373cc79a33aa549a33103a6a326b048a318efa3a303bbf6a2d83857a29d72dba261d6a7a259d89ca2372188a2295087a217c70ea1ec136ca1ab0941a19412c4a182ed4aa175148ea14e76afa1420650a12e173aa0f4b976a0caedd6a080481aa01e78aba01bbd6e9fed06579fe9a5a09fa770da9f9329389f7ae9399f703c7d9f3864e29f301fdd9f15208e9f0c2d2c9edc103c9ec9046b9e982f339e9200a39e61ec939ddf733e9da1d89d9d7fb7f59d61f9a09d2cdb5e9ce3e9699cd819f89cbfd8829cbbc4d49cb63c509cb37fcf9c9f790d9c99dbb79c9880809c95f7039c5b79cd9c3c55cd9bf0c2429b93c4089b132abb9af2cb469acd50339ac827de9ac13af39ab03b509a929b739a89f3939a59acd39a26ea7199c4945f99950c929992999d99851f97996c8bef9964c022993981e698c55aa7989691d3988ae67e9842f027982219a5980d538597dd071597b938ab976d409397669c549715f98f96c554be967d5365965aaaf7965a47a3964963cb96453b0a963a22bc961b1ddb961a4731960e467095adfefb95635002955b0afd95400bae953d9bb194fe2855947e339f946858ad943e353b9400b35793fd7e5f93e4c22293c739e293a3cf119386039693836f9c9357c67e934270f2931f7ca092f78cfa92cc56a092a2a67c92a23cdc92824707926546f5925cd58c91fbb68f91d42e80919c333e9193ee39918bcd799178eeea916abedc915e099c913ed52090fa8dfa90b4deb390b39c0890a69cdc9094fd2190863d67907aecec906598db8ff20bb98fc39adc8fbd84bd8fb8535b8f90a9ba8f5647e88f50344c8f211c288f205b3e8f0d44148efe845a8ef827ca8ed965b78eb966498eb5d19e8e9ce3198e6a52ac8e49f3378e2378c98df544da8de5e95c8dc2f49b8da4b3108d9bba848d7c14068d40157b8d3d65008d351ffb8d1a20ac8cedc1ef8ce4c0c78cc23a2a8ca83e858ca666fe8ca38a7b8c8607898c7b87bc8c0822a78bf667f98bb0d13d8b9fb0e48b5d849a8b31db7c8b1355ca8aeeb4da8ae8b7278aaaeb278aa780db8a8448558a7664be8a5c5c058a5601578a0646a589ed913289884c9989831fc0896ee3c6896366b4894958228922781a890eb85788e121c188ac6cf788969050888ef3b1887463f4886dbb31886b36ab8863445988605265885aff5488400005883c04108823b8a487f3868c87ef7b7587b79abe879799bb87871620877a9258870b05d6870832d386e7d35e8695e8ad868fe69c8678695f8676a6258671b191867134508657bad586240835861bea9285d587df85a3c785858dba7f85601a51855b5b56854c2a44854acbf085415475852312ea850e2fa084f0b05284b87b1784b1498b848b92c584825383846b335084356761840f66b383b4d30a83b17ef3835b1535830ff8628305b08082e37a4382bd791482a3a75482797e3b8229c5e682247953820146db81dd3cc681b5c5f5815bf626814a4d1e810916d281071f5e80fc8d18807fed8c801e381b8007d5687faea4047fa832dc7f84a6cd7f81cc717f21c19f7f197c9a7efe7d4b7ecff9057ecdad107ec1e85c7eb4a1fa7ea2b0877e8c76c47e79fc8e7e71e0737de8ac177dced0707dca8c577dc9b5ad7d5e6ece7d556da67d3acb2f7d331df37d16381b7d12be7e7cfd27e87ce78fcf7cd347887ca4ba477c6f59dd7c6714d87c5a12637c4c15897c45484e7c226c717bd900e67bd2c6d07bc99ec37bb312227ba93cb27ba512cf7b8b05717b736e927b6c0c097b4973277b31b3607b1ca4987b1ae1047ab627c57a8684337a7350507a63d0597a5815b67a56a77a79f2d2f179d1694b79967ca0799327f779890afe797f644b797bf65a796c012f794ba1ba7948a19b792a749979052a47788de0617874433b782c31fb7823074177f506ff77c3e8ad77c0e88e77b48e9d77ad56b77775383e776a91ca7752437d774a098f773560e5773401f276d4448976d2e52276c98e9876bde5ce7666b022765e515576059f0975c1db79753c5e5e753865647534f5c77533ad5f75296632750d32f174ecd37c74da6db4749ce2cb74738b267465153774554cb1745257c57435dcc9742f6373741822887413973773b4486073ae1b7a739e13c5738b5460736ce52e73651a6f73255f24731c743373161b5272fe32a872f05a2172e0e9b772cafc0d729ceb3072345cc7720db4d872039b5371ae7e8c71a770f5718e6245714be3fe7125b6b8712060b070d5b64570a0e190704c7a737033124a702e81f5702cc1677012b2d5700646f96fec506d6fb7bcb96f69d1a26f56393b6f4f4d3c6f3ce7746f3715e46f0e16f06f08331f6f055ec36ee184876ed604e66ec0d8fb6eaaa11a6e8af9c86e6497606e4c03866d4dfe086d2d75cd6d2d0ff06d127a626d03ddc56cdbbdb66cc6e87a6ca1520c6c2f1cc56c0ecca96bee446e6bedac356bd175956b88924a6b622c606b6220ad6b4aa2666b2c26526b17ae816b1281c56aeb61cc6ae31cc76ad847a66ac81d786a98336c6a87139c6a752c956a668b616a35c4036a33f6496a20eace6a12cfb16a054e0369fd08fe69f265ea69e209af69da67a069d9c4aa69d9531569bec55b699b24f56984bbc8697c266b694a13b068f8605a68f7c45668f692a468dfd84868d39e5268d3309168cb0d40685f47e76856a839682e562b6802f29a67f9c47f67f17f7a67ecc7d367d6802b67c99df9676ed99767551b19674be545674a849267138b8e6702778766f18f9066d1301b66718d8f665a6408663cf07d660d908665fe26ff65ee3afb65cb679965bf53b465ad1c266556dcb4654e97af654baca66549770e654596876533986065308a8e6516f82c64d75c4064982b236485d779645f82be64573db9643f27ce643de368643c3e6a641ec85964105fd863f5e20f63f1267863efd79d63e4630263b9d46f63b7d4fa6363b3dc635ada1a6357cf9f634fa333634f8a9a634b5330634602c263348b4b6302bb7362e673dd62b8abda62970f4c6257822e6253f93a623fb3af6230504f622b7ae8621eae8c61f075ad61eaa39861cfed7261b5376461946e6f614c461b614a3c866143c9b16141f7816133a9db6127f81f6126f83260f825d360f2fea460f2738f60e27e6360d5318160bca23a60a86b65609a91b5607b9faa60395ce56004a42a5fb1116f5f73397c5f3eb3025f3c6e4b5f383bd65f2b58f45edfcbc05ed83ba85eb9b7795eb547565eab45195eaa89e45eaa5a935ea95e505e8142195e80580a5e55f3d25e52736f5e400bcd5e3f8d1e5df60bb35de459d65dd208d45dc4761b5dbc31165db4b53e5db2045a5da131c75d300ad55d2d62a75ce7c6735cbca4455cb264f85caa513b5c9bcb375c9221355bf8dd575bb8ec975ba471415b5f3c3e5b1fa1125b0b871a5acfdfff5aab24b45aa9e3515a9cbe225a6b347c5a3cab785a0a3c8359ebaffb59cb27c059c510eb59bccbe659a1cc97599d647859714904596645e3593f03ff591604cc58fdfab6588f2b0958414ec5581eaad658174f2757b98767573e017a571e38315716f7b756d375f656b081a456a2ba74551e174f5519ca7855169f9c5509649e550777a554a19823548e2f4f543dd1bd54277dc4541f45a653ad8b375392eb9a53928920531792875310edc9530255e752c3d91752bb2fbd52a350dc529ad0485237b556522fd382521db98452172d1b52152ba7520889a75201f0b551d51bf451ccd6ef51c518ba51b4bc7f51b1d7a051ac777a5191782b518f44a1518b095a51839e33514ed93b5113173b5109ff6e502d56fe502d03725024be6d50224d945009bf1e4fcc274d4fc992704fab9f124fa932fb4f88aac04f6b51c24f6353814f30ec6b4f2002ec4f1f7b514efc86ff4ef0a90f4e4535054e2cc2ef4e2179ee4e1180e84df502e04df121734dea99164dbd42c54db443c54d8439034d4923514d26aaa54d19519d4d064b304cfd4a084cce2ffc4cc5eaf74cc4e9b24cbd7bf84cbc13bc4cb3ed484caaeba84c90f8f64c77a5674c6e04a44c6b03674c2f50af4c17363f4c0ef13a4bf3f1eb4bd5fff34bcdbaee4bb2bb9f4bab8fa24b8a87ca4b7e92234b73ff934b279d904b073e1b4ae2f01f4ac2a6784aab0bc84a9342114a8a24304a87382d4a74e5464a0e3ae44a0bacbb49f6923f49d60ef249ca766f499ba901498ed17d49868c784984d3d34982068d497f850e496b8d29491a0a77491770db48f9ab0248b5953848ad5033489250e4488ced3548864472484353844822f026481fbead47f1144847a030a94797eba4478347f9477e8991477cec554771f1f5476966e54768c4f0472864b747278ea4470e017046ebd44446e723ca46aa0bb446716afa463034ae4620b198461202f445f17ab945ee112045abcb3e4594a7254594440c458edcf64573e4974569b7db456556f8455ba4984528818f4524d8d04523384f44f5dbed44e0602e44c9bb42445f33c644396c8244180b3044131e7f440723e943ec2b8a43e9063843c892ad435c24c243529a35431e39c1431aee76430fc9f342f9c8ef42f1bf5a42e1531942d6d49d426d570f425e018d420816d441fa656441f4644041cc890d4194dedc41747f6740f2b24540d3c00040b2ae63409bb188408e7806408d5814405271b0404917a83ffa83bb3fecc65a3fd65e573f95280b3f903edd3f4f46a73f4ddf973f2af5563ee51f2c3e63878e3de759b13dd5bf543dc78d9a3db513f53db12c053d73dda93d4df9953d1f56a83d1222893d0145e83cf900e33cde01943c8df2e43c74bd503c4e06473bd6f9273bc2b4a63b979d9b3b95c2db3b5f58c13b58da6e3b4a3ca13af5bc643aad27803aa004603a688f2639ccdf2839abfeeb39a4e9e539848a70396df62139642afb394e9465393fa496392d63313909cc2e38c0ddfe38bcd28738755820386ccd8c3852d4993832fbd2382e1f0437fcd16337e63d1437dc71ee37d6576937aff54b37a59116375ff391375b7aa33750d9d6370794ee36fa407136e5147f36d40625369457673670c3ec3654b8e13653c78435b17ef635796ebd3573ab1b353953c13530efab352a719c34e90adf34dc3cd534c2ff66349dfded349257ad347d9e7834552d2c3446346b343479bc33e7043033c6a4bb33a5cde433856e6f337f8a9e33605f763324519f33151d7c32f5e56b32b5747132acc0af32a8d2253274ea55323eebae31fdb56231cf60a831c71ba331ac1c54319b57c2316f895031697d643164f315315e9f6e313e3ff93135b0cb30c424a630c06e0030856329306e60bb306503b430139eb52fe0cb8e2fc3d7242fb686ec2f9711f52f6ffe9a2f4f9f252ee018382edd4aa72e9ee1ec2e72571b2e5f2c782e590a242e4e76902e291e7b2e118b422de7e82f2dc7e6182dc415832dc245a22da6b1e32d89d6a12d7c73e82d2c29f92d20ef592cd259e32cc108d02c57b3762c526cf02c360ceb2c2995632c021d942ba0b9b92b94eb342b8482e42b7e77312b5f836d2b599f9c2b4aa0d62b3de5752b21e2442adc79322ac77d742a91ed602a8647282a6912a22a55b9d52a225ddd2a1622c02a03bcad29f1dc5629b218e5297ee24a2970e299291be15729144f2b28ce00c828687df7283f18b2280bb8712788430c2765dc6d2756b2c7274ad9732729b42326f684bb26e34ca426a30eb2265077de2649b0de26331f222624db5026045315258e88c025782f542567b036255f28e9254ae8a4253b134f24d3ed1224d113d924b0b464244da73e243c7662242d5bc12328fb57230ca14b22fd450322eda7cb22e9acf922d1351b22b402e722574d04224f72dc223ebe2e22115d0e21eb215221e2dc4d21dfdfa921c7dcfe219f6fac218f239021758bf62158fe7b211fd6cd210b8ceb20dcd1ad208189f52075599e205813a220438aca204292f5203762d92023028f2017b69f1fdf97ce1fcf8c7e1fca27e11fad62641f96dece1f51e2191f4262351f36283f1f21d9fa1f132e241f054aac1ed1f7d81e95b6391dae6f321d4658951d3cb0031d2b50c51d25d05a1d085c731cfd246c1c99ac991c8ac9621c5eadab1c45560d1c2a28301c168b601c0733de1bc0ec9d1bb18d1d1b3da2ee1b0a0e651afed8321ae9862a1ad75a011aaf3d351a9c288e1a5d62691a2e1e901a0fefd71a0b2a3e19e2bad119b5b877199f2e99197ecf2419798d6d19527cf2194fa0f419300fd518deee071847bf3618329d2718177bc11811883217f7161717f1d46017cee00e173c6ab91737bb6e15fd395a15e8b1ed15c2c8ab15aa496a159033bc156513ff15218a7e1517d14314f0bed614a1945a149c4da4149842a1148d703614868e001475804d140ca39f13e148e413a8ea3013a7ee8c13a012981397edd3138d6dfc1387665113712c6c13314f7e131e750812fb429012d8ed30127003d7120760ea11aae43a117a06eb1174684c1158e422112b4e7e110ac64310da285510d68edf10bd1ed310b90305108fb487107fa7dd107ea2821073fa37106cc0351015d897100133c60fffa8830ffd3dcd0fbf69140f6e84670f6a434e0eb716860e7a861a0e37b0070e1314790dfecc890dfae7ff0df020270d16fda60d130b910d1136120d029c250cebf9150ce98aa60cc3c9d40cc38c710cbbb6a00cb8de480bf5e1100bdee25e0bad1a500b8558ef0b6440080b48803d0b33fd930aa9c2e90a094ede09d2d9ac09baef4309b25171099a8fce097c0b8209446f3b0930894709262db008fc5f9e08de0c6c08b43d53088195d1085749120822592e081e866e0812d6c1080c364707a8d03a06d5902e06ba9fa706a892fd0697ab55060bbce805eb34ad05d4127705c7e34005c5b40705bebe8d056dc96a055f10ec054e8b9a050c145304cb588d04bd49cf04b4034b049c556c0458f02003fd098e03f7edf503e11bee03da1cac03cff60e03c7fdcf03c4652a03bbd342035f6ded0349221002fb082502f382e302f2c32002d7c3d102d08e9102b8c6e502a5f71c029d5fa402720af1021ac4120217f4f0020ae20d01aceeaa018c666f0174a4cc012ca64e010042ae00ef7ea100dceabc00d8320a00ba4dbc00b4103800ac1584009b6887000a064c
  | 8 => 0xeaaa769ce08de2dadf4eb17bddc6f86ed75044aad5305a7fcd2b94cdc6244624c603bde9c5779a28c30c0c1fc2e917cdb951e7c69964c02293836f9c9282470790863d678e49f33786e7d35e846b33507d12be7e794ba1ba74ecd37c7012b2d566d1301b641ec859529ad04851b4bc7f51ac777a5191782b4fa932fb4d064b304c0ef13a4b073e1b48f9ab024573e49741747f6739848a7039642afb37dc71ee347d9e7833c6a4bb33856e6f313e3ff9306503b42f4f9f2524b0b464197ecf24099a8fce
  | 9 => 0x39642afb
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x39e2250001e934200012820500025921400009323200004d2420000002150002882050002812350000d530200014520500012a21400024220500023c2150004902040001fe2420001bb2140001802350000002140002c52310000f02230001302050000e32140000292200001c53410003342150002102040002dc35100015720500028721300051c2350000852150002663140004856130000012320001062040002dc3410000dc2240000d772300016a304
  | 5 => 0x32323000373350001130350000021210000a7c350000a0b2050005093130000593500005e326000053a26000088e20500001026000099421500072c214000993215000f532060003f81010006ae303000b36321000370b130001f22020003fa2060006a0205000395250000c452050011373030003153040000ec3400004d036100077c3030010e13600010e6340000cc03610002013010001b220400081d20400034fb02000ee6221000a08216000da136000008d21000081e20500094430600014d20200008b340000e14205000648a14000f5922100026d213000eb0206000fd02600009172160002cc350000acb24100110b360000aa02360003943410001b03610002fd361000ec430400090a314000424314000076331000bf52060009823510008f8214000978351000ad933000016935000023c213000c6626000010d2050001883610007fd330000a652040004bb206000c7d350000264215000d8d260000185301000ca6350000498260000d64205000966331000b8d35000004120400079622600037d216000c26204000461a5300093b223000ff92150008952130007722410001f6204000d002060008b2241000770214000fcb206000b523500009c0350000893306000a3d24000027d361000d84360000850206000d3126000010f20400092e750000116241000333205000014320000d31250000304206000da1305000d02206000bea26000102920400012b3300000a82020007c122100006b33000040d2050007132060000cf3600000b22050007072260004f83500006ac206000e14206000aed205000436215000cfe3500000bc361000211320000fe13610004712060002013610011002050000c32040003843600002cf226000004210000084360000d45360000a7d2060007a33030001cb302000243310000eac3400004df3400007a110000015b2150005f42050005f4206000be43500009512210004cc34000028c2020007da312000ccf3400008362060001e62020008d5351000f1d206000d9620500096d21400010e22400018ca0200041a3410003092500007852060000542300001b035100050c250000a1f26000067120600004b3610004f620600077d225000c7d340000368210000a65206000a9a21600008a2060007692240001c6350000b22360000188321000145206000c0b2060001392020005ea20400002b36000017036100074e6340008be2050007452150006502050006523610002ec3210000412050000102300003ad3400003893030000fca5300000c361000cd62140002983410008c42360001603600009873600009553400002ad203000c8136100019c2030005fa205000927205000d8d2500002062150007ad20500012b350000ca636000086d3600010bd350000657350000c6e206000c452060004763040008fa215000648613000bf22040004d9b5300074e614000cc9205000d453400003983600001593200001d92210001173150006ea3040006db303000abd204000d9d360000ba920600009aa3100089124100008a2050008be2030006ef2150008be2040005d2330000e553600005a535000084f2320001e12150002322050000cf3500000b82100006c03210001c521500092f20400112b360000a86361000b252500004c92150009443400004c32050003c2a31000020215000001204000507350000bf220500081a24100084f235000d5e3600002a93040005d12040009bd20500024336000055336000078920500006b36000052d2140009172130004603600007fc241000e20360000262205000515206000165202000a3d25000005a330000c65350001020205000af82040007882050000a0321000065304000179321000226206000bf2206000de420600033b350000dac2150005fd20500000ba020005d12030005a32060005e42350005df2140002052040009c03400003fd205000d32240000c3e2150001292060008c3306000ddf350000bad2160008c73500006ef216000005340000ba52210008a520600056d2100008c1215000013223000104203000948340000d5d3600006b061300004420600092e74000103a206000269361000329a14000d53205000156214000325a040000ae2030005582210003722150001562040003c2b0100005934000020e3600004b0206000dac216000ccf360000f5f34000090b205000f232060007b1350000539360001020206000aab341001124360000a1f24000048a205000deb36100036c340000d3124000018b2060003ba20600056d215000bf13230001313010008612600006463400005646120000fe2420007dd3500006172600006f320400054f2350000ff2050004532260001fc3600009df2060001053320000022020004502060001ec3500006d3232000087206000ddeb02000f4e20300011736100042d2020001b5206000db97210008da214000243350000eff2250002dc250000b523600006b02050009f0330000c6e204000588351000498250000795205000c0b2050006902060005743500001a735100026320500007a2050006f32030005902060007cf22600035b20600014520400100936000079a36000073e3600006d323100088036100040d206000f2722100039835000089a3300007e8206000b3e2500001c07320000012010000883230006c13500010c9360000eac3600006b060500020234000057a35000097b2160000fb2210003c52050003ec25000085520500032921400069020400033b360000987350000bb536000103a205000329614000a4a2320002b125100033f20600012b3400006012060002ec35100048c205000d8d240001042206000a35232000348240000e65360000473215000ddc22400037a226000607215000ba7205000b9436000001a20500001c33200001b32300043b2400006fb2060002d1225000ae1205000742206000616612000232204000c3620600052136000008e22100064f232000e40206000eaf2210000113200001753010001fc350000f6f3600007a736000027d30100013820400002920600000e3010000622060002ac21400057b360000e1a2600000cf340000ba92050004c82150003db350000426204000609350000323350000b252600003ca205000054240000a0035000031e214000319216000020210000828205000c1b3510003ab2100007092040005702360000a7a140006463060002fc2160010a820600088ca21000a3c20600076d361000aa720600034f730000f812060002082400005582360004d96310003c2a51000d492600004062160006ef21400054621600011625100057024200045b21000006b3500002dc26000062733000029f2600003cb20500043e3430009fb2040000be2100007a436100037d21500052721600066c20500098d305000a72260000828206000e7920500113320600004b3510001823010001382060002ac216000dbb223000e2d3400007b220500003d302000d5a206000bea250000f81221000c21350000f9cb200005d1205000e5535000086d3400004bb20500009024000001d2040010002060005fd2060000542200000de205000da2313000f163150002071000003462350010f33400002522040008343420003332040004aa21600024d64000051e240000185302000b4026100040a3120007e32060004c22420001023020000a7703000506224000047200000be4360000bcf2050007f43210007732600004c22320004bb2030002c42150004bb2040000fcb430009bd2060009c9340000015202000606321000e402050001ef2040010f336000028b3400003962040008762260001542200002cf2250002e930400086e226000adc351000ada3600005bd2030003092400001d52060002ce30400001024000057b31000010a320000336351000e2d35000008b3100004aa2240002a721400079a35000025c3510005f03600003fa2050007ac36000028f225000313330000c8e2400000ff2060004eb3500003f1226000117301000c9f3630001712060002ee3530007a821400007d2510009432050001b520500095e206000df920500015420400024a360000b013600001753610000c320600090b206000eb82300003663600009483500000f13600001e923100059020500015e33000023c30300043d3410007d5350000d5320600083c20500008720200029135000106336000095230500021921500020621400083c2060001092060006b820500057b35000012332000086d3500004c8216000845a5100112b350000ca52060000f9203000c572160006c720600064c206000d45350000f24360000082340000dcc20600035c2360003852410001ea6250001f1205000773250000e532160001d9225000204215000d01205000a02361000538205000a02351000464250000b94350000a017210009c03600006573600001a4360000eb9360000e45250000aba3500001a02030000a6206000dbe20500065635100033324200021435100025420400075e34000033120500027226000041d204000013220000729360001093a050001702300001c32230004c82140003a63060000642010006ee2500003042320001e23510001012100002d82360002d62260007f3260000c32206000bf52050003733600006ee2600007ee2050004ff3610006e234000098d3600000352260003b323200072b2040006dc206000118100000eea20500020421600010d2040006b820600035f215000b1e20500094836000074a3040008f7331000ea92040010bd34000020e350000eea20600021320200014e3400003492060000772320010e02040010752160002532310002d523200040c24000057b3400000c5204000ca9203000fd5250000563205000133340000fb434000010b210000331206000785205000d5c2060006a520500050e216000fbb21500002b3100007e320500034c2050000a92160001a7301000a1f250000ca52050005af31400011f34000008d2150000aa3030006be35000053f321000b5d360000a3d26000000c301000264216000639351000c6e205000258236000e4526000002b3500001dc216000d01206000e653500003092600002bb2060004b2206000041206000ee52600000c320500000c3510000c635100092e720000175351000bff3600001ef2140003c2a410003943610008743600007e6321000ba62060004e93410006763600005d8350000a3c2050001df332000008310000a452210001ea635000e6c360000023214000ca920600015c7100008703020000e72050005e42050000883530003c836000015c6130002a522500054f2360000fc63100080f3600002ef31000013136100054426000080f3500005bd205000d453300009742050000223100007952060007993030007dd3600005533500003423500002d235100012522600028c2600000323030001422120005a7230000d2fa0100040e206000b013500006c7205000459351000dc0340000ead2260007763310007ee2600004e12260000143500001b421300015b21600005a360000123360000a042060003296150004c72030004c921400026c6300000461000007ae3210004f62050000e6236000533223000bc62040001452050000c83010001012140004e720500034236000009836100004b3010010633500000f534100018ca040009432060009b13500009a53500002803400001f12060000e6242000b95321000d96204000952360000676350000c002050000e233200018ca010006e626000001e2020000943030004d03510005b23400007b92040006de3500003d435100006220500087a214000a7c3400001412100000f7320000b562050000e62320003c03410008982140001a0206000cdc34100006523600017425000046f3400001aa20100086e22100002f22000068b261000a252160010f33500000402060001c734000009ab5100006e231000329a13000769204000325a0200030d206000e7920400000e36100008a2040004093230008552060000433500006c13400001af3020007a73500004002060002d62200008ad361000ba720600001e236000398340000d9620600047120500065734000028230100084571300096a23000002520300003522300002f2230000e920500018ca050002ef360000ad73500007ac35000070a36000032134000088533000105eb20000c51351000c32205000008241000115360000bef20500000521300000121400085836100036c303000588321000ebf20600002021600001e2340002fd3510005d1206000ca9204000f9cb21000d1e713000ccf3500007f7260000ead206000d4722500011535000095d240000f332040007842060004b220400078126000077d226000850205000609340000a5a2040009143600004173510007ee2040000a9213000618b030003ea2050006502060005163500007d721400075d225000a05a2100054034000050b20400048e34000092621600047a2400003ea20600036634000020e3400000402040004ff351000d5d34000033320600071735100038435000049120300007020500032921300026930100098e2420009e5340000a122500005a320500045f205000a0721500027d341000fc1360000d84340000be8350000a402150000c83510009ec2150002cc36000041a263000138203000d84350000169360000a11205000269341000919b130003673600001ff2160004222400001c063400095a20500039526000076f360000803350000def225000c23230000a082150000232150002cb20600075836100058d360000e79203000329613000b3e260000346205000e2d360000af23600008703140007ae3040001d421500001025000074e613000c8e2600004f53600001c521600098f225000c032410003753610000f1350000ee52050002a630400068c2140005b3205000c872030004e933100018ca0300028f22600071f3620001fc340000d002050007353600009ec21600029a2060010f933000058b2150001e1216000667225000af82050000a7a120000983410004d9b02000e0d2060007052040004df3600009cc2050001d421600060933000047c3600000cf3300008083150004cc3600006e62400001b72200000412030000532020000332200007422050005f23400001b03410008b020500073e350000ca022500051e250000e842050001c0a0300032b36000013b223000b75a02000188351000464260000058350000ced2500008f82160008193500003dd20500068b241000372216000d04350000206216000eeb3400010c93500003c8350000b7d215000b733040008c421500076d35100065636100065535000000e34100066a360000de26320002812060010a12060001d922600012b360000093202000eac350000bf520400040f35300089521500051e260000b6620500005a3400002bd2400003c20000000b22060000a76040000022010003dd20600095e2050001c9340000d5d35000086e225000bff3500000a32060000d2361000c7a22600076f350000248206000de42050002962600006ab361000e8420600037a221000ff62060000fcb03000ced24000000f220000d5c205000c7c3500007ab2050000bc3410002463040005c03600008a3214000de3205000d4d3600003582100001502060004f3340000955350000d6c2060002d321600087031300038e3530006d130600038d3420009b0352000877340000084320000e04360000b812150006e1a03000b81216000c2c2360000682040007722430007b2206000d043600005093030001fe2050009f0331001063340000fd02400007ae3030000583600004ed260000f5e20600073120500006b340000325a030001382050003297120000032010010a82050004d9a03000ddf360000ad7360000e1c341000bdd2050006ac20500029a20500055c361000f98340000cff2050008083140007523600005163600002dc2040002761010000e623000081d205000de3206000a1c20300007d261000ba62050005382060008be206000ca920500104220500077d2210001ff21500095536000063a3030001d7261000305353000370b030002ac213000729350001081206000f53204000076321000bde304000ba4340000631206000caa206000956205000b92225000fb5205000f83204000c21360000d6d2600007752060006553600002e135100008d2160007142050004e936100019b3300004fc331000a8b3600009f62060004b42030005b6206000bf5203000131351000012262000874350000a7c360000e0d205000836205000dd12360004982400003ba20500026c0000007523500001dc2150000d2351000426205000241221000958360000425350000975205000db42250001b835000064d243000cff20600024d00000007d21000021432100052f361000a65205000d9023600001e2300006632060005c0350000ecd20500032d340000b0a215000f3320500007b213000217000000464240000459321000f7920600068c2150009882150004f836000007b216000c8e250000714206000834352000460350000243340000d70241000d40350000667221000058340000eb93500001812100000983510008e435000040e205000e34205000b9d231000b01340000b9a62100081320500012a223000e043500001f93610000ae223000fff20600015a30100055c351000156301000ced2600008c7360000a57360000e79206000286350000926215000c362050010963600001de35100011a20500058a30600048321400058d35000073833000002e3200008de215000d712210001c73500007a734000018c0000001833400001cc350000018202000aa5205000b5620600001322500088e20600006d261000d39206000346236000af2350000370a430002582300003c03610000632620004833030000452060003ad3500001ea7340010bd33000010e331000ea5205000e6c350000045205000fbd36100034fa42000d6d2500005da20500000e3510008b82060005b62050003282130008d53310008b020400008e213000bb53500006963500003322400002c4213000dae250000d9e2260001c6360000048302000ac6323000280360000ad3204000f532050002cf2210006553300000e821000024820500056d2140003ad330000461a03000eb020500007232000026f260000116261000aef3400000ea00000032136000023c3020011202050001292050002a721500098e216000c9a2310000402050004362160002e62210002e222100028f221000fd0250000052320000b34216001017204000e04340000d7b2050001f6206000f5a3400002fd321000b6f360000d2622100009121000066a305000d02205000a7e340000031320001009340000be5226000280350000ebe205000043360000232206000be4340000a4d221000775205000956206000126350000a3523500005f301000a33214000abd2050004e12250006e23500000a23600007c721500005a350000094353000001202000394351000a07214000655340000012252000bef206000645351000368215000126340000087205000014340000425360000bab241000a9a21500028b3600010bd360000b2235000027d3510005b52400003c0351000de420400007a20400090e30400052f351000d962030008232150006da3400001603500002693510008bf21500000b000000805350000b47226000b66214
  | 6 => 0x22522400017836000019bb500001973010000197040005196030000a7a6000002d360000028405000655a600001cb20400016e1000000024040000e637000002d3500000e42210002c2320000360b530002252040000553200003e023100050d3300001a8604000598e30000006260000028f030005ea10000016770400035e32000044a2240000d8a500002af30400057730700012df40000384e230001f9a5000061fb4000044232300045022500027161200043fa510000516040001f022000003110200012d1000000a020500003eb50000681b4000002db5000030da5000011371500053e340000731a500000c022300002c7600002ea716000276a40000443614000467a6000002810100014c2070000a37210002e671600041a7040004c83500001f53210003e9b30000075a500000d9704000550b6000047d351000123100000322205000384f040003c6237000028f410003da232000252a0400068670500063d2050000a7a410003541010001e623200027d3600000a9732000354e530001e5b30000347b530001cdf050000a3a4300029ba60000084100000422a510004c8b500000024050001ad204000294321000002f210004b7e430006302070004ab61000042d21300061da600003b020300017b603000384f050000dee030003f060600014d3600006f91000004dcf030004ff2070004fd2070003a4a1400066eb600002887140002ea6050003956040000d9b50000037715000029a5000046f22300016f330000058705000412a5100008c21500017b7050000762200004262310000fc3030002e432100014436000026f10000002da60000006a600003cd340000519a40000354e230004362050003b420400024261200015510000000210100062c20300000f73400041fe030001681000000802260002b27360001e63500000b037000075db6000049c3300000a5204000003a40000339605000002f4100008c6150002571040007961000002413030007967040004b7621000307a5000009371300005a60500036ab500000e320500063d20600029eb300001383700003545000002aa100000598f300004ef2060000af33000000250200037610000008ca430000a6361000006a300004b063100057d6040001f26050000a9a500001af6140002ea61200053a306000400224000039b30000167a50000217b6000004322000032010300017b71200063d606000421b500004a33700002e6612000189320000657f40000320e520000537300000a9a6000021aa50000012b500004b74050001512410001253500002f220300014f2410003822040001a8614000662a050000f1a50000570b04000384f52000662a0600038021200023b330000366a6000006fa600000fc2030000963600007b3a030000586050004b7504000051b600000d123000019f3050002a533000074e2100001d52030001a6614000703704000421a300000da7050003f56040004d32060005816040002c662100006472400042a32000073210000056435000001b2030006d43400001baa30000320e41000039100000320403000084a040001eb32000025e7320000992300000121000003b2100000094b300004b7e210007412200000def21000077223000051a60000281712000064a530001a87060004f9100000731a600000b23030003e5235000239a6000021aa300004c9b500002b26320000a6b6100003c2200003d7330000295206000457a6000012d500000028e310003f93210003e223100072410000058060500041ff2000003eb210000576030000ce2050004ab61500007a3700003eb20600020910400030db400000d7b500000d8750000197221000354f42000058716000051a510000537310001e1603000167b5000077c76000057a203000056a61000056a410004a26140000842060002fa2050005522400000eab500002c61040000507140002c6e2100030db600003d4a0500025710500009e7600001e83050000f33600004ff22700009d2050005643400003c92360001cde040000931000002ba2050004362060003452050007706060000751000005c1b3000043cb500005c1b60000372321000350b600003f43510003b66140001af7130005aea03000084a05000002e3100041c3500003177050004e4606000039b6000003b3700001aaa630004a6b60000039b400004613030000b62030005b1206000042a430003e976000000b3030001f2a05000628330000268a210000e63500004fea60000094b5000005d35000003ea4100076237000001523400011c22000004a2200000126020002c6e510002816130001a87120000043010002c64040003ac6040007623600006a5b40000633b6100005a6060004217500001afb300007811000003a4214000583b300001e06030003e83510001237040000441000002b2100000182a500001fe60300032a2260003292360003272150000132100005c97150006cda600001cca400000f83030006a932000002c74000040c6040003222260001cd1050001a7100000182b60000320f540000813020002037040001cca3000057da040004b7e510001452030005e06040005a732100054b6050005ecb3000039123500041fe13000009a4000011b2050004e76040005bda500001cd505000308a240003122050004366040004366060004a6a600004d226000031670400045d223000481205000028a320002e67060001096040004b53200002d6a6000029eb40000417e1300038461400042136000029bb600000a9b410006d52300004ab612000029100000028f0200020910500024f23000037c236000028f430006433600002fa207000720a600000492070003722250003a47150003c1f0300076c1000004e17060000377140000222020002522040003eb2070001153030002f020600033f23000005870600017420700041b6040000b0360000086a500002e8225000050b5000007022000019ba510006233100001a86050002e020600018522300077d1000007b3a600000376100000a635100033433000017630100041f405000443b300007af3700000fd3230000f620600061a320000203a050001afa30000012b6000044520600002637000035d6310001cde2100065c206000002400000203a3100004030300041f501000633b310002bc3200000a67410002ca2050002c12050000a6b51000002f430002d02200004174050003af2210004ed20500002f310000352625000421b6000035122500045022000005170400035061500044560600066663100002db400000a2303000096350000347a5100041750100039d6050000b8220000354f1000020120300059b260000643b6000004131000054b606000141f03000617370000239b3000049822600061db6000049722100011b2060001cd10200000fb0200000422100000d35000012de520000e420600039cb60000006a10000643a3000067db6000056db6000049422600025710300035b3210002a2a2400012df030000882120001aa732000036310000417e24000268b3000000d2320005707500006cab500002a32040000062300002452050001f22050002d973000025a61400041fe410002e1a40000056a510004cf604000268a600001ad2030005ecb600000e22030001cdf0200060ea310000433700005d3303000656206000517b4000015930200008cb030001783500001686050003b2a030000006020002c67200000d8b6000038f2040002b2a4000007a360000086b400000216040001032210000c7323000259a0400032b2040002803200003a0604000479215000329206000053a6100008233000060e6040000a710000016a3600006302050000c5b5000015e23000011ba050006571000002c6f0500011b6060004b9231000583b4000006d3300002892060000f62070003622230000ff20600031520500032e2060000dd30400020f2200001a61010000da606000633b50000462a610003d5a6100066f3400001f03400002e670400048b61400039ca6000008a2420001bf203000155604000006100000039b500000d5321000320e0300077bb500001491030001a8713000155b60000141f21000053b500004b7500000021a05000262a5000038450000027a20300005d3700004ba6040006caa6000076ca50000214b600004fe61200045022600020910300011f3300000e42070002ff2060001f2b610000211000002c6f200000a6b3100005a706000284223000141104000655a400004c9b6000036db21000262b50000075a61000270220000118202000028f3100060520600001120100008b6040002f42050005b8215000581a6000004e220000260330000523b6000063c60300014435000012df5100000e220000003b2000022120300052f330000384e4300067870500036da500002ad35000014150400036f340000417e540002e520700061e6040004a335000001c3210000ec30300051b2060002d82240003c1e200000d12230005a722600004020300025ab3100077d6050001136020004dcf040002e5203000075a5100070e303000029a610000dee530001d4b610002cd21400078a2030007246040001d4b5100048bb600002dba6000005d23000031b351000050a3000039db600001d41000000d13300004056100004fe6040002032050002cf205000022302000360634000075a600001231010007722060004056150002ba323000354f400000d8b300002582040004262360001a76050000122020006dda6000005760400011ba0600047c370000002f310003bc7050001d4101000654a50000092203000053a5100038b6040001253600004a6a300000f11000000427300002036050000d7b30000217b5000044761400047723100045f3400002817060005cab400001cd1040001a86120001ca22000024b2060000802210001392320001cde2300003b3050002716160003ab232000053b600000f7b50000237a030000e560600016e7130003091000000c322300025210000077060400037a2270002a7204000674b6000015d10000024932000043620400016871600029c23600030fb600000ab34000001f30300040c10000030fb03000141e5100006f10000036f2270003453030004b21000002c123000072810000002636000077cb4000057640300073270400029822500001031000032e2070001491040001cde510000a47040000587040001cd4040000ab303000028f040004d1b4100013b2310006d832000022920400054b7150006621000005e95000003526050001d4b50000002a02000576f24000086a300004571000003471000002912360002aab60000569b60000217b300005cab3000057650000002d76000006832100022120600014110500041f4030002132040002e8206000141e0100021e20500012de4100002d7500001392310007037050001bab6000000fb600002a260400071933000003e70300008470500035d2260002e233000063d6040001f9a600006f926000000d340000002e0300028b2060005765040005b12040004174030005ae636000491321000202a030004fe7150000fa2030001893300003ab3500002187040001be10000002ea2100024261500035270400034e23700012d104000029a310002e1b50000205204000354404000320e2100025820300028f2060004dce040000def510005386030002b835100051ab500001fa213000462a50000077305000141a0400078136000044560500079fb5000039ca300001ff20600035d231000019b600007737400002842130003e22370000bcb300004d110100036f221000084a0600046210000076aa5000016e6060005d5b4000041f1010000272420002b2b4000054b61600016e6140000a6a63000019a50000738b600005386050004ff20600077ba400001692200004fd2060001f4205000168612000141e0400026c301000576f030001d6b60000002e50000029a5100017932000054b10100034e24100002d3400001d471300002d10000041710100068c20500006a205000354e5100003110100027162500015ca400004e3b5000036ba500000301030000d0101000464203000006660000093b5000008832000072da40000576e2500050833000021ca050003c9231000009100000239b400004126030007af30500068d2100004656040001d46100003eb2050003526350002e234000009521000061db400002717140006f9a600001ed2050005dd23000041ab600003216040002887050004b27600002a2b600004213400006dd74000013cb2000014c20500034e23100007720300011b100000203706000708330000576f31000141f25000087220000167b610002d6b6000041f503000167b51000457b600004746140002716150001cdf250002036040000132300003e9a400002d9b50000320405000017103000514704000000601000252625000376606000657e03000421b400001f91000002502060002441010001f210000025c2040001ee2210000b230500006630100077c3500000002020003a47140004b27050003d4605000731a40000412a41000417503000320502000654b30000006b3000030b2370000bc3500005282260001cd5000004a33400003bc100000597606000781b400003396250001d6a6000049720600007d2400001eb22000012df54000237a50000422100000352705000643b3000030522600006030100077cb5000072c22000024e2060001b920700029bb4000000210000030f10000024262000061da4000017b6050005296040002783210000bf23000060e60500035070500052822700029130500005a1000000bcb50000576f430003237040004272300002e66140002103500001e5a600000646060002527060000847040001393300002427140000dee410002f52370000a6b2100059c2050002b9100000681b5000035270600017f2200004f9b400001fb21000053b3210001a4a1400059b2500001982030004a2b6000057070400014910200077c1000001baa40000164100000320e4200024261000002420500061ea6000013cb4000065d203000570b5000022f2040004db22000026c3510000de1040004af3030005d87400001cd100000178323000003a3000035fa0500028f2070002c65000002232050005aea04000097330000019b500005f6a500001a0205000141103000000a3000043610000022020600030b236000141e2100008b7060006f96050004f8b400004e3b6000054b6130004a2b400000da602000294230000203a6100004335000055330300047c351000096340000182b3000003432100027110100030562600053122000008e10400006760200002eb40000167a6000047535100005310000028160400017bb600002042050001d421000018eb500000d973200075db3000020a20400012d1030004b1706000141f0500012de51000276a6000002ca5000021c7060002f5235000237a60000190207000123a50000141e030000a673200012de42000141e410001f9624000119b530003d735000020120600004da6100011b6040001414030001a66160000233030004dc4030001f32050001f261500059c20600030f6040005d810000005610100023f321000003b500001aa7610001f820600003b3600004dcf540004dc1050004d82230004192300002a12270004dcf240003e974000017c207000481a060001a81000003a41010004e4100000316b600003a62050007246060001e56120001b223000007a3500002df20600066610000072db400000a372000012d40300006821000005d232000006b600005b01000003b2715000320e53000028e520005823500004dc5040002421010001ccb500003c31000004ca223000283206000348a2100066260600016d2070001d32040001c410100009d3030002802200000def540004e460400041ff51000116203000049221000320f0100051aa50000308a040001ce20500014370300016a2250001cb2050005cc370000654a300002f020300073d2030007a0205000050b30000050a60000643b40000286216000576f5300008470600077c34000025e301000417f51000320e430003382260001a7704000308a050004cfa6100061560500003b21000024271600021c2050000577040000d96340000e57060002b2b6000058b30300029e61200041c330000796705000259a050001d123000032b2050004abb6000032920700066f3500004c83400002a12250001f260400029eb6000041ff240005764050004dc50500005d3600001bc2130002886040005c53300001da2200005a07060001e16240004213300007623500000a7a61000321605000143b5200021c6050006e8b400001b52050004cfa3100063a20300014f2060007ad33000066fb50000405b3100071d3700003152060001fe6050001a47160002dba020006f62030001ad205000056b510002d6b300004c8b300000d7a4000027322700041ff40000517b50000141f540004b52200001e5b600004dcf31000152220000417f03000576e430004f810000044520500056d6040000c72030003c1f4000019f32300036660400029832000057a2040001a42140000a970400070c370000445a040002253010007af3600001afb400001332050000e51000002952030000de10200032e2050004811000000dee5100066337000012f221000576f2100077ba3000012de40000057b6000016870600072da5000008b7160006fd6040006f13600001a22050000dee4300072db500001e4206000328320000123b510002f420600003ea50000237b6000019a2250001443230000c52400005c1a60000028f010007a13700003204010002e5204000576f050001b4203000028f51000475350000119a030000d8b200004dcf4300057610100003110300012120700039d60400062d3030007853500004d435000065424000004d712000348a500003e9a500001932210000d0612000262b60000056b3100024f232000467604000576f510004a3360000354f50000271635000028104000354f03000348b600006667050000da70400063020600043ca300004bb2060003fab50000443b400002732250004ba20500016e7060002cf2060003a0b500003313200002422160003a0a50000654a4000057650200009830200018921500007560400023f2210002e8207000417f0400023162500061c30300036837000077ba60000009a10000647b300000285040000677320006ddb400002e1a2100003eb400000263500004e23030003d420500019a321000662a040006cf1000001f03200003201020001f2a0200030032100068f30300050835000056c3700002af2310001f270500010a320000781340000222b30000320e050003ac6050003c72030004b1605000053a600004dce520001162040003541000004ee220000292a02000002f5100017ba60000564330000064705000222a600001d4a60000738b500004ab704000164a510004ab605000643a600000662210002d6a3000008b61200076a6040002a7206000043360000321a600000021040001f830300066e10000000d3700001676140001252300005c1a500001afa4000003e24000011310000016220400032371500079fa4000024f23100066f7600002ea60400024263000076aa600000bc750000654b40000002504000728b4000001910000000663000004da600000c5b4000077336000003761200032050100023f226000529a60000164b500006cf6040007206040003e936000021ca0600005e230000168602000347a50000110b300005bd70300072460500023161400036da600005b0b500001cde3100027322000020eb60000773b600001db604000182b40000028e0100008d2500000af230000462b5000028b20700027e22000017b70400005a6040000ff22100041b60600015120600072db60000423230000569b4000021c6040000aa3300001e161500019b7200005c223100067ca610000676310000d7b400000376150001f9a510000297040000fc3230001ed237000031104000155a600000d0b510000df2050001e0b500002d73410003841000002e82050001cca50000075b300003612030000025000001d4a5000015560300041f40100027163200075a33000015cb600001652200000d62060005a93030003013600005b0b60000239a5000016d205000009a3000036ba40000538606000075b3100041f10200011b2040002973230001d6b4000050d350000075b610004cf7140001ad22300019b3200000de100000417401000598f500002e6713000445604000276a30000217a400006f13500000b8320000576e41000417e030001d52320000196040005386040005e0606000088360000417f24000417102000015230000417f54000002e2100028f2050003e9b6000019bb200001f96340000d01000005093200000751010004163200002ba2040006cda5000030db500001f262500055070400030da600001a661300073720500063c6050004503200003396150004c234000052c220000143603000411206000009a20000237a400002d6b400000b9221000656207000569b300001602300005d83600000021020001ed2310001cd5030000b62070004d22700003176050001902030005ea60500003d303000422b50000167b600007376050006a5b600003521000000062400002426320003fc2060000d8b400004213500002613230001dba5000021ca040000846050004656050004a6a400005b12050000f7b600001bab300004dce4300059d22300016033000025c205000006b100003e83500001f220200002cb50000191603000119b5200010b2040000f22030004fe60500036832100067d7040001893500003f6205000012a0200075130300004d60500030f7040001a8615000732b600002e1a5000016d2040004c36040000f62050004dc40500003763200034d2030006a5b3000000fa130002186050004dcf210003b26060000586020001d52360005b16050002316150003ef2070003882200000a22010004e171400030f6140003f62060001f26020000c570300020e1000006781000002893420003fa7040002b9b6100036a100000044b520003ef2040001cde530001a7a600004dcf500001753200001283030001d6a3000006a2030007a13600000b63230003f23210006787060002bd3700004dc1010003f1323000119b6200019320600009720700006fb300003e52050000d7a20000000b500001136040001403300000e42050000506120005d8b600005703600002ae30400057da060004747040005a82500006e8b30000012704000412a60000268a50000121205000320f520000cd22000036bb500003e52060002d1324000308a2100026261400022f2060004dc50200008ca140003d5a400005a01000005b72200000cc221000647b500006ff20500022320600008a2400003c1403000481a0400059c20700072e3030002202070000f924000025eb4100066f100000002f520000a6761000576f540000a3b50000029b610003c1105000075712000182a400000a4605000276b500001f2621000029b3100075db4000030f705000110b500002e67150005f6a300000216030000a770500008b70500026e3130003b710500057da050001b52320005806040000de6230001f9b4000039cb3000002d74000078135000043ca500003c3a050002e661000024520300004470300038cb610000e22050000c56400003c420600020a20500019030300006831000077bb3000040e3400002ed20700006fb5000006460400036da3000054c37000002910100011ba04000474b6000011c32000075db5000002810300020120500021c20600036ba600000d0634000028e510002571020006fd100000188242000079303000029a3000051a603000570b600002d9b600001d6b50000028e0200030137000046430300055a2230001cde2400038f2240004b11000001f820700006a20100063da050001ef3300003f56130006667150000d0b600003fe3030000ca2240000b72030003a12060001eb2400000fa340000773350000120101000767b500002d22060002a8203000421a400003c1e5400016e7020001cdf030003b13030000c56030000a76020004dce5000019160400054b6040003b2604000217b40000351227000028e410003a1207000647a400000bc6240000284030001c83030003c15050000eaa4000007a2230001cde5400020c220000681b6000005c20500003b3100000126040000c03050001a76040001ccb300004cb2030000a02030005e133000014b20700015722700012de210003c1e24000002103000050b51000167100000002e5100030f713000417f500002a2a260001512320000a7a3100040c6060002db10000011963100014f237000019a6000018ea5000073633000006a30300067ca6000014c2270000f7a6000031676000068661400021c60600031760600047d37000004c221000182a600000ce3020001d6b300006cc3300001e420700063da060001baa600000d7a1000047d36000004b2070000bb3230002c6f040003c1f3100072fb600001372060006633600006a022000005a6030004dce410000a3b4000008a2200002d220700002850000026fb500000a02040006575000001402270001e3202000002e4100006fa400000024030001f0330000242a160003e9b400001ed33000030db300000013030000d13500002037050006cd6040001d6a400000537040002aab50000110a5000038cb5100020910200006b2300002a920600021c2040003ccb62000000a02000155612000462b600000c7340000703b600006ab207000421a50000155b5000029eb5000077da600001cde0500008c7160002cd2100001fa3030000a46040002021000001392300002dbb5000012a23200036220600000f3020000297140003205000002ad35100012d40400061e100000051b2000015123600015021500028160500014f236000738b400001cd6210001242210004b433000063d20400007b2300000be3500001a66120001a471400014c2260004e370400003520100036aa6300016320300036220400012d5020000de5000006156040000da203000003b1000034f20600039560500008c21400002f2270002e532300011a2370001a220600006760500053a7050002503320002ae32400039510000029bb50000028e0400013630300063d6050001a87040001fa2140001402250001be6130000802250000da6030002b971500026c2210007817600000883300000af34000003d22300012de530000232010003431050005163700004a2b300002c237000018734000010b2370000427600003c1e520003dc2210004762100001932260000786340007967060000b42060002ee3030000632100001e42050001cd10300000f7020001072270002ea1000002982200000377300003bcb6000012a236000647a50000457a4000001f2030000152310002036060000132210001f2a030000a3b200007092100003a01000004ed2210003322050000d83400005e01000000762260001892160002d8227000009b60000003a6000032f2060006867120000576050001be70500012533000012422600041264000033b20600061da300000dee310003d5a600001a86320001a761200010b24200008f2210002b13230002cf2320001a66320002ca237000576f040004b7f0400016860400033220600010a31300032f20700032370600011a23600006fa3000008c715000002f240001c13700000f92370000a4100000141f040001aab4100029e7400000a6751000581603000320f0400025eb510004cf7150002dba500003aca6000031320400053a70600036f22000006a3230000e52050002bc22700015561300017d321000370b6200023533000014b20500030c2060001cd50100010961300040ca0600011f2310002cb32100010b23200012b2040001a86060001693200000786040000566340003132050004773300000536140003082040004c87600003042060002596030000853200000e56050000b732300019161300000b22300030c20500010722500036aa5000077c75000007f3600006cfa500001236040004471000000216020004e4a050003013500001362230002c6e030002bc34000063720700044760400063520600075420300029c2320000dd2320003042070005fb2050001a410100078f210000239a300003c1f4300014f203000012a600000293010000de4040007a721000030c2030002982210004e633000025e10100038b1000001917030004477050004c9a600002ef605000583b6000025e3410000eaa600004d224000051aa600003b70000004e47060000f923100012de430006cab600000723600006ca7040001512040000de5030000e022000010d3130007872200002912370004c310000006fb4000019b100000110b600005703040003b20000000eaa300005801000003c14040002d5105000728b500006437600002c64030001a8714000071323000288100000412a500006787040005d83500000a9b600002c720300025ea030005bda600003507040001813230000142000000543200002c6f24000276a500002c61020005a071500016d203000141e0500063370400051a604000366a5000079fa300000dee52000203a0300025020300066e705000123614000202a06000657f530000def500000d0a500005501000003ae3030000792030004f9b500002627020001d676000001d3010002da30200041130300019170400011370500002e61400000f6040001a7b610000b03210002242200006571040002c65040003487500000dd2370004b71000006356060006dda500000cf3300003d41000001f820300002961400020e702000517b60000094b600004b7e030000d061400020d230000009b4000025a6050003c140500053a100000214a6000008d2210003683500003c1f2100026a3400003d5b6000048b705000225351000006b50000657504000000b600005c1b400003237050004ab1000001d4b4000003e64000054c305000422b600000ce2070004227040005343700002526050001cc10000003f30200068110000053a6040002742070002a422000000fa6300000831000006a3130000a52370000f7b300001792200002c6e250000a4206000366b60000217a500003ac1000004ff20500001261200032220600038cb500007302060004fd205000730207000079313000252a0500043c7400007843700000182310004e170400025ab6000026d2270003c1101000767b600000453400001772030002c6502000191b210000ec3230003cc71200008b60500007561400035f60600029ba500003b710200009a2270000463030003176040000453210003c1f41000384e05000347b600000d8a600001917050005e72210005a06160006f966000021c1000001d6b100004dc50000066f74000029720600057d60500021f2100005003030003c15020000cf22000012370200063c60400022020300005360400012de030006356050000376160002ed2050000d0b5000035e34000011b60500012d4010003b32030003be3700001491010001423210001e22300002502050003e9340000239b600006867040001fb3210004bf2210001cdf230002913300002c6f3100028420300039d71400021ab500000982030004dcf4100001f2010000802070002d96320000983400000612210001fe606000581a5000068b3030000427500002af33000000f712000276b4000008a237000283226000133323000657e2300061db3000077c74000025ea510000a52310000dee420003a4b030000a4204000569b5000008522000046f2310000102200007036140000822370005b1a060003a07140000daa030002252210004ef207000008203000214b500001a8716000517b300000e63230006787130001cf22300009a225000003b6000012d10200002ca400001443030006571020000eaa100000782260002c6f4300057e205000109a60000028e0300004460300057d2040001bab500001d63600001a4a160003216030000d0613000029b50000012a5000072961600041ff500003396040000742160000936140001e922000034300000025a705000037101000598e520001aab51000093a500000fd2030005e060500015b37000008b704000647a3000006c23700038cb3000000b340000322221000237b610000da100000003a50000231b6000065510000012f2230000e22060006cfb6100019bb600004d320700076a6030000622270004d1a030006d230300044822000009ea6000008a2310002ba20300066660500005a6150000d87400000a23130003c36050005aa7040005e9f230006cd10000077e2030005ecb4000039ca500000586030005bd603000635604000085226000039a30000002f030000c33030003707320000822360000eab400002042070000bcb4000019720400036aa6000012d50100020220600053ab0600009b2030000333210005387030006192300005e9104000155a020002ac2030006dd3500000e5a050001df330000075b5100023160500060ea6000010970300028f22100039cb400001a661500067ca50000530206000320e0400015ca300001f320700040ca420001aa101000078626000143a500000a13200000d8a300001aa34100006f6140001a932000002961200017b6040003ab33000025aa610002e1a600000742140005e950400000e3100002382210006786140006ddb5000024f205000317100000395a6000004e3300005e9f400001ce3320002862100003692200000d8b10000731a3000005b33000006c2350000217040003fda510004c3b600000bca610003b610000012df0100020310000035b37000019d35100030760300042b32300077bb600005cab50000056b210001e8204000657f03000028100000539303000657f52000028e2100000fb500004ba606000062226000053331000703b31000042a6200059760400039d7040007817400005e940000046760300077d604000580a6000047723000012df520005f520300000d3100002bd3500001d32070005a07050006562050003431020000c630200053720500009d31300016c3210004b23600001e1b60000249220000268a3000005861500057035000003d2030000576140001ce203000053b310003e020400052c3300000362100000a023200000664000041f1000001cb2070000bca5100043cb300000581000003c1e50000576e040001baa500001dbb61000465100000738b300000757020004cf6050000712030004057040004522060001c222000032372400038b6060003e632100006d230000237b510002d50000000b4207000659204000598f510005aab60000674b5000066fb400000de1030003b6b50000075b500000d9a60000354e400004c91000000802050000ea2300001ed23000035e2200003a0b600004342030002c6f5300004d6040000372100001bc216000214b300000a76120000dee4000072fb50000598103000021206000421a6000047c3600005e9e5300033960600019e2300004c87500000756100000c5b600001b52070000fd3030000272370000d07040006ddb3000041b1000005e9e50000141a020005633400002c6e050000bc7200002c64050000a760300061fb6000037c230000647b400005302070001e57400005985030001ad2070001afb500003cca4100077376000068c20600002f2200001fb2260005f6a4000048120600054c36000047410000008c7140003042030005aa10000039cb500001afb600005e91050000285020006571010004b2b6000015d604000657e530001b62030003201000003f560500031636000048b10000073760400045d203000000a60000203b610005c1a40000686b60000202b52000732b500000de5010001a42160005c1b5000029e34000007f33000036b730000523b4000053f20700003e100000405705000222a400001cd4030003a0a6000052910000063ca600000a6b410001415000003c1100000028e530003023700002522050002c6e43000445204000029b5100001c3410006622050006622060004093500001a871500019a227000443b500001cdf240003813030002d73400000376130000152410000132310006bc7140005a0712000657e4300012df420001aaa5100060e1000000216060006574010000024020000ac320000002f0400030f6150002317040006d4360000141f240007aa2070001a4b6300017b70300007622700041ff03000276b30000119a060006626050000272350000c73030002e222000079fb600003d13610001aaa61000576e05000292605000028e42000141e020002d51020000a71010000def400002880000007071000001cd50400005761500002db60000292b600000b42050007a53300001dbb51000307a60000674b400007b3a500004816060002c61010002db7140003c0372000598e4100041750000043cb600000def53000123b6100000060400010f3020000757140004e46120002e61000000217060002c6f51000002e53000654b6000013022100009d2030000511000001a46160003c1e0300036073000005433000035e2300003fab600001a861600076ca600005a01010001b620600002ea3000034a2700005507050005761000002a03700000883500005bd604000002e010005981040005e9f250002a03600003e636000035522100061db500005b07160001a8101000051a50000784360000347b500000a7a5100026e2300001a67150003d46060002b2a600000d9604000051b500005aea050001852030001e33020003f43700001cde250000a76050000723300000a4a06000529a500003b060300016220700002b21000009630300039d1000000676210005b160400008c1010000d8a4000059850000036070400029260400025a7040000012040005ea604000009b3000047d3500001a461500035d704000086a100000d7a600001cb2730005b06040004a03030000e633000043660500076c60400044e220000019b200002b96140001e534000005a70500019f313000012a3000079fb300002483400004056040003e337000047c350000225302000615a600003f0a0500008a241000113603000000b3000001631000044633000029ea50000012b3000002120400040c7060001a4b530000a47050006cfa60000657f2400042b37300054b1000002aa70400020e7040001212030002c235000029271400031610000025c2030001e5b40000348b40000354e0300036836000041a1000005e62210002e67050003c320500009e100000643a500000c0303000028e4300029bb30000268b400003753600006683300000042010003c62030005d8b400007817500003f0a310000df223000239b500001b22730005e91010000d7a300003d13100000a4a040005e9e23000737a0500043ca400000def43000546220000053a500005b06140002bc2200007731000006ae2030006caa6100025aa60000039a50000598f54000281603000002e2300025ea410004e471400067ca400004e17050001752200002272210005d5b500000f1b300005b1a040003c03200000bc100000598f400000bcb6000037060600010a2300003e9a60000078a260000eaa5000004331000037670500028861200017a2230004a6b4000066f750000182a3000014110000040774000002e7130000d0b610001f43130000a3a60000276b6000005d3300002c6e41000056b610005e9e430000b82230000182360000297120005e940100054d240000262704000138330000002e430007aa20500004274000030760400070770400001b30300005010000009b2400001916060003767040004ef2050000b223400041fe400001cca600004c525000021700000053e3300004a2b500001192060000ea630000237100000006a200007671000005412500000bb3300000d7a5000016860300077375000007872500070e35000027e320000417e04000149105000006250000203a040000b4221000268713000012714000436a050004a6b5000020300000010b2070000802010005981000000b222300054220300059b240000009b500003c1f500000284010001cf303000347a600001e6340000141f23000141102000141f530006633500000def030003fa1000002e53030000a4603000006a5000008460600033a340000029b01000078a2400017d2210004d320500066660600019f3030001512030003b6b60000239a40000598e5100019ba500005e83030003d937300004d6030007b360300012d40200072da60000598e420001da3300005701000004b1704000110a210002921000001415030000462030005f16060001e83030000d91000000822300000b52020003f0a2100012df5300012d10500012df430000f7b4000002eb50000118204000000a500000007020005b16060001196060000b7303000094b4000012370300002810200009e7040004fe1000001d6a50000086b60000384f130001d6000000002401000139350000028e500003c0312000598e3100008ca160002ea6060000623200000cd30300012d503000039a210000c5260000086b30000141e2400034835000015e273000109b600006ca1000000672300006a13030000a61010004dce030001cc0000000a6341000050a4000003eb600003d51000001ac2050000ce2060006546400002b9b6000047537000014150200020e7120005e9f5400016e6050007932300002ed206000666604000348b500004b7f2300015227200010e101000615100000141e5400007723400011f304000481605000123a610002d03200001196050000303030002c6f5400006222000046760500036da400002ee36000044e2300002eb3400002d974000002c3500002e1b300001ba0000000285010002b2a41000094a50000481a05000078621000783220000003b4000002ea500004b170500012d5050002e73700002621000006c83400001e1705000712320000405b600003b67040001414000001fe604000141f010002d9a5000007721300010f202000354f1300067c603000123a510004ab10100036bb400000da7150002bd36000038b605000399730000348b3000016e6040001392730003e9b500001fe70500056d61400053a7040000c5a600000f7a400002db60400055e3400006207160001f270600036bb3000019d30200000fa530002c9370000067a300000bf330000436a060002c537000000832300012e27000003c3300003c3a2100012df2100056f6150007522320001fe7040000d7b6000032171200040c7050001ac2060006d43500006fd6050004c8b400004fea0200012120400000250100056fa1500014c206000203b410006331000003c1e40000110b4000043cb4000019b000000028f52000005360000375350000767b40000421b300004812040005ea6060001703030002c6100000003a1000041f500000123b6000011e2610000377160004e710000025ea610004203400003bca600000de403000214a400004f13500006cb3030002ad370000598f43000093b600000da6130001162700003167050004bf223000519a600004816040000def5200020e7050000de1050001aaa4100003ea600001910000000def4200049ab5200014b20600020320400008d2700004d225000072fb4000012df3200026fb60000392323000039b2000006770500001332100000020100012df02000057b2100010d2700000db2350000a02070001db1000004e76050004d2220000268b500007201000004b7e530002352300001a4614000182000000123a6000015b350000141e2500020ea600000de5020000382230000db2360006f332000039ca400000dd23000002e1000003ac714000650203000288606000067a020000c81050000e560400044510000005d340000214b400001bab4000047c321000657e5000072da3000004d7050000c5a400004b71050002612050003d63400005d83400001a77320005fb2250001fa2040004c37160001f2606000514b13000056b410000a6a6100072f100000576e0200012de5400016e0000000d0a610005122230000f62720004c9a61000654a600003222070003f4350000501205000447b6000004b23000042176000009370300029ea60000252a0600041224000008c21600056db510000053100003b26050004b7e5000015cb3000019b7210000de505000445a06000093a600003e9a3000027d37000056d1000004ba60500036bb60000019b1000033a37000008022700001b23100011010000014f20400056f7140000d0a510000c5b21000412a400005aab5000077c360000647b6000009e7050005083400002b97040000a523000056db5000040c20600072a32000002420600008b7140002d6b500002b9713000657f500002d91000002e1b4000008cb630002c6f0300041c2230003e3350000262604000094a600003cf20300036f32000003632100000d3300001686060001e5a5000015ca5000008460400001b2230005632320003e837000000a2120004042030000def310002c6f410002d9b40000039a6000002c3600000073030005e9e4000000123100002ea40000728b60000141a030004a7a040000dee01000203b510001410000002582310003f0100000028f540002c6e040000cd31300003ea4000034532300012df5000003331000005d2310000a9a630000972350004e1100000633b600000a220300008c616000523b500004c36140002df2070004c37050003ea220000647a600000a91000005b07040000c42700004e76060004b7f2500002c100000384f020000da60500014140400049aa6100010b203000002f0200030da4000041330300002420700008b6150000952150004753600000972360000def230001237130007b32030000a332000077cb6000008e1050001677320003996230003c1e530002162300000676060002ee3500006351000002eb3700000d0a6000008821500008722600079fa5000012de500003aa2030000053700004ed20600013d2030000993300002e73600004ed2070007613600000a9604000094a40000422a5000061f100000006b40000532225000002f5400002cb600001ed2040000e430100036f33000011f350000057a60000021a06000088216000203a410000872210005fb207000093a6100046f2300000bca4000011900000002840000041b60500033910000003e60300052c2210005cab600004e4a0200052e22000014140200029ba2100016e7040001130000005e9100000141f510001100000004c37040000da70600015c7120003cd3200000dee540006626040002c934000010d2210007706050002c53600000c5660000094a300007a020600038cb400002253210002fa3230003f51000003d4604000093a510001833030002a2a21000598e5000073020500012de320004cfa6000051c236000094b200001916050004477040003c15000004c963200012d405000583b500002927040000eab3000025260400014110100012df410006b1303000086a400006e8b500004b71010004b7e23000773b400005fb206000009a500001dba410001f9b5000019d221000141f410004b7e540000e57050002d6a5000043ca60000002e0200061da5000021037000050d23100079fb4000063d1000002a432000059522100005d2360001415050003b33030003526150000fe2030001813300000f700000079020300012d101000006a4000042723100048b70400021aa6000028e2030000427210000272300007a020700036b33000077ba5000012371200005d2370004ab614000217a300004b74010006012030004fd22600016870400038cb6000006fa2100056f2150002b2b50000707b6000004f2150005d876000070420300004e22500012d504000082270000655a50000674100000347b400003ac70400043fa610003c1f510000ea0000004f12150003f06050002b134000043c3400006ddb60000781b600005672300005662320000e57040000c5250000598e400007b3a4000004f2160005b11000000e5000000562226000058a3100004e22600067db500003f5606000053a6300040c6050004a6b300001e5b500007722070004a6a500000d07140003c11040000533300002887040000a9b500000da000000050a6100025a1000001ff2030000d90000001ccb400000553300000c5a500000d8000000523b3000006760400005a703000707b5000066e7040000d700000041fe50000029a60000422a61000058a210003c036200012361000053020500004c30100003a22400018936000027d3400006dd3400003c36040005ecb500003f43600004ab7050006f96040002aaa51000457a500005ea61200057d1000000c80000000937040004ec33000028860500031761500008d301000150210000119a040003fd704000436a040004d52350005e9e0300033a2420004656060005b1a050001d4b60000007313000348a600004c9b530000311050006f13700007376030000284020001097040004f8b600002952310002a0350000075b60000028f530000281050002b971400019bb400002e1b6000002960200002c3400002522060000cd3530003e336000026f704000457b53000536226000781b500000671000003e83600000242260004512200004c1236000761370000310313000021a04000002e040000c63620000802060000fe3030000c436300001f23600035271400063da0400052e22100043134000057e207000050a500001f9b6000002cb40000462b400004ba10000000f61500057d2060000285030001f9a40000141e310000bca600000242270006861000002d22050004c83600004abb610001aa36100052023400043322000038410200001f2370005d5b60000174204000086b500006dda400006f53030000012030000007040000676300000a700000004d7040000072030000a600000011360600051f2350000273100000992200000ba341000552341000124220000773b5000025e74100019523000061fb50000643a400002d963400019d371000275340000002f5300000210500002eb30000003b30000002f2300012de31000384502000597605000028e5400001c34000035010000016e7050001ac2070003d632000008d26000009e0000000842040005caa6000000535000057e2060002d93400003cc70300057d2050000285050002ad3600003753400000ac3620002eb2420005e061500021d22100050f2310002526060000c8102000366100000569a60000002503000009a600002912320002d6a400000d537000006fb60000320f0500069e3300004c874000077bb40000237b500007a1350000354f530002eb3230005f6a6000005521200004d703000182b5000008b100000268b600000a6a4100003820200072db3000057d6060004c9b400002d9b6100015ca600005d5b3000018521300000d2300006a5b500003d5a500005453210004e42050004ff2260004c8b6000002960400008e0000001676040001aab610004922250003177140003541020004f32250000dee50000028f2100008b00000041fe23000474b500004b7f50000002e5400017837000006b3300000bca5000008600000041fe5100026d3210003217040002c023000073b37000009d3230004eb2240000493010004e46050000a220500027b30300001b2700003767060001e6330000002f500003545020000025050004171040004f8a40000417e230005c1a3000042174000015b360000133303000597100000155a50000417e51000384e530005372070001cdf04000002e240002c6e230006dda3000006c3020000d06040003f060400079fa600000842050001d4a6100041fe430000750000004352060004e31000003803200002cf230000028f3200047921000057076000000665000019ba60000643b5000003321000002ea6000066220400005c2030003177040004bf206000002f01000384105000635a060004056140002e6712000417404000417e500000670000001c1360000141f430004d72360004c9a5100008c61400005f30100006770400033a3600004ce235000119204000049205000457a030002d97310001ccb2100011360500032010400036a60400000830300053720600002eb6000026120300009e36000021ab40000028f50000001223000657e4000014d3700007733400001a671400011960400005770500010b205000443b600003bc7040005e06120004c62360003205040001e5a400001443700003d5b4000030da300000da60400028170300025020400005a00000074530300005800000009eb600004dc10000005700000021aa4000002c750000292a6000008e102000354e4300004c30200044e22500001c2200004171000000a7b410000510000006dd7500006e8b60000072323000050b400005593030003a07040007701000000212050000577030002dd2200004baa050007031000005eb32300078435000001e1010000757040005b8a150002df20500066f36000001a1010004cf1000004b27040005c97140001383500004051000000d9b600001ef3500007b22200003541040000216050000936040002e53310005a07040001f22210003bcb61000270230000123b500005b87140002d9a510003d5b500005d0307000001201000576e030003c3606000109a500004f9b600003f02050003231000004a321400006f7130000402230002aaa5000049aa5100056d7040001253700001f2a2100003e0000004b7f0300004920600008ca15000002e520004b7e040002db7040001cde030002eb3600001a870500004c321000761350000133203000352716000110a300000390000001d4a510003e22300000370000000c565000027171500042323100041ff540002e73500002d51040000757240005bf3070004fb3200005093300000d8350000058606000288a31000320f0300041ab50000384e040001162230000f7a30000320e5100049822500049722600042b3030002c61050002e232000043f630000405b610007aa206000029b600000586040004942250000d8b5000066fb6000003100000042723200002e000000384e0300002d000000005220000296223000086a600001d4a4100005871400005771300008b6060002c9360000029000000039a400002c6505000411203000028f420001aa741000028000000737606000347a6100019d321000320105000021705000384f0300002da500005e9f500005e9f030000210000003236050000f7a500001dba600000284040000a76040002103600000190000004f8b500005d8b50000519a500003a620600010960300032f2030000f22050000d9a510002322320003a62070005aa6140006fda60000354f540000a6a5100001200000031832100067d10000039da600006932030002ea70600000f0000000e2223000354e50000588313000445a050006ac3300000273400000eab600001c13500000f3370000654b500003841010002b9705000009000000281606000050b600003526140007722050000c5a41000720a500000060000000a7b510004217300000030000005d8750000002000000232221000000100000384e5400057322100061e6050004f7635000028e32000141f310000000000002ca230000358321
  | 7 => 0x1710600001ab3000000050500001ff4000001ae4100001de0400001a403000029e10000008e60000011e24000006f03000010e1300001cf54000019104000019e2300000fe64000018500000019e61000003e4000000ce03000018f60000023100000018f6200000ee62000016f62000019e5300000140000001940400002340000001bf43000015606000015f23000010712000013f63000016104000017f26000005f2000001510500001410400001310500001650400001be50000012f6200000de6100000de0300001550500001450400002ae03000021e5000001350500002a500000011603000012104000000e2100001af54000030b50000002a50000024100000011f2300002bf50000012504000015e04000021f10000018104000022e3200000c603000019f03000018e63000020b50000010f12000011101000018e2100001e70300000ce24000021b40000021e1200000ff6300001f60300001010500001150100002ef1000002fe05000002e60000002e3000002650000000f10100001710500002da60000017e23000016e52000020e43000018e53000010505000018404000017e6400000ef61000019f6500002df20000015e63000014e51000013e2300000f50100000e10400001de03000012e6000001610500001fe13000017e1300001ae30000017405000022400000012e5200001510600001410500000371400000e50400001f500000013e0600002140500000df6300002140000002f50000001210500000d10400001aa6000001ab60000011e6300000be61000007603000020406000013604000012b20000015f0300000d603000010e6200000010000000d504000000f42000020504000013a04000006603000024e06000009e6300000fe2300001770600001110600000cf2300001f405000023b40000018f0500001010600001ee5000002040000001f50100000c10600001ee4300000ee51000003615000017e04000018f25000016f65000000e4000000c506000008e61000015f2600001071600001fe64000013f6200001de50000007e03000006e6300000e10500001de43000000a60000017f61000006e03000012f6500001860500000de53000005e5000001f400000005f50000005e5100001fb50000004e6300000d10500002d61000002770300001ef20000011f2600000bf63000003e6300000770200001e504000010f16000002e5000002de1000000b10200000ce1300001610300000a103000016e62000009f6200000ff62000003a20000016e5000001d405000012b61000014103000015e23000012b51000010612000013e6300001ee6100000b502000019100000015e64000009100000014e52000013e2400001d504000003a6100001ce2000000ef6500001be40000012101000012e62000016e42000009500000028b4000001640300002070300001ee54000012e53000015604000008f6300001de6100000ff04000015e53000014e41000015401000013e5300001440300002be50000013401000001a21000007f0200000c721000015a04000021710000006f61000008104000000400000011105000007105000018a21000011e23000023f50000006105000012e4200001de2400002161200000df65000012500000011e6400000df40000012e50000008504000010104000010e12000014e40000012a6000001ab6100001fe50000007505000010e6300000650500000f10500000fe63000029e20000004f6100000be5300000ae4000001c40500000510300000fe24000003610000011e13000011405000003f6200001af1000000410200001c502000002e63000009e5200000e103000028f30000010e5200000550300000ee6100001040400000b105000004a6000000cf2100000310500000a10400000ee5200001960300001ae2100000450200000fe13000018604000021b30000003e2000001ee0400000f40500001360600001e40000001ce6300000be0300000b60300000350500000c62300000910500001b404000023a50000024605000010e5000000ee41000016f5400000e40300001b400000008e53000030e60000028b6000000d10200000de6300000fe03000000b6000001ce4200001de5100000c500000007e62000015f65000019f05000014f5400000de51000013f25000006e21000013204000024f05000023b3000000210000001be52000008105000019e13000012f5400000710600001d40000000371200001aa5100000de4300001a40500000d402000018f04000018100000020500000026f30000017e03000006100000004e5100000c10500001f10100000ce2300001a502000018b6000002db5000000ce1400000bf65000003e1200000770600000bf04000005104000001704000011f61000024604000008a6100000fb2100000ef06000004e6000000410500001ae63000010f65000012f40000002f61000009f6500000ce6300000310100000c40500000ff21000001e6400000210400001ce5300001940600000ea03000023a6000000f70400000c10000001ae4200001950100000250400000ef5400000de60000006500000008f65000002b5000001ce43000012610000007f06000026f50000006f62000019e24000028b5000000ff03000018e1300001be4200001ff0300000b10400000a10200000be63000007602000017f0400000be5100001ef0400000ae4100000df5400001df60000030500000005f54000019e5100000910400000ef04000017e06000009e62000029f4000001be32000003b20000004f65000017e43000009e5300000be23000008b52000003f6100000960200000b404000000602000012a50000002e5100001eb6000001520400001ae53000021f50000012f60000009e0200000cf16000009404000008102000008e6300001eb5000001840200001c400000001f63000014f20000008e5100000710400000210500000f603000007e02000006104000010a50000006e6100001ae43000018501000014e50000011e60000007e63000006e23000001102000020e5000000de4000002da50000019a04000026f60000026f40000017406000008e43000008f20000005102000018e6400000810000000150200000fe6000001aa61000003b40000019e64000007e52000005e41000007404000019a05000017504000006e51000004104000006404000004e6100001b40100000e70600000da60000018e03000028730000004e5300001df04000003104000017604000003e62000002500000019e05000018e51000024e03000004621000003e13000017e25000019e5400002f606000010f3000001aa41000000e6300002ff0500002bf2000000540200000bf5000000e20300000bb50000010e60000003f20000000500000004e21000004404000013f04000020f0400000bf52000009b50000017e14000008500000003e5200000340400001a500000002f6500002cf30000009f50000001e53000008721000021a60000021e40000012b4000000f70300000110500000bf0300000470300001a102000030e40000008f54000018e24000000e6000000ce0600002c360000019403000007f65000003f40000002f50000006f25000008a40000015a0500001071000000da4000001de6000002ef50000016e0200001aa30000004b52000018e54000015e43000014e21000017e65000013e43000015e0500002df60000002102000030f40000002e61000000a21000005f43000012f10000000f61000002e5300001ae20000020f6000001a400000004f52000019101000012e32000028500000000104000006605000003f15000017e1500002ef20000008e4000002cb60000015621000002e41000002f2000002ee20000000504000012e4000000df50000010f10000001f6500002df30000027e60000001f04000011e4300001640500002be4000002de3000000c606000010e32000012b60000004f0300001540600001440500000fe05000016500000013402000019503000024f0300000fe43000015504000014502000013504000018403000005e2000001fb40000019e06000012405000011625000016e63000006e05000003a3000001bf4000001fe6000000ee21000015e21000010614000012503000013e61000017f0500002db40000010b30000017403000010a60000000e51000016e40000008a51000011406000012e61000019400000018101000015e54000014e42000013e54000001101000010406000017e05000011504000001e63000030f50000001e5400000de1300000010500001050300000ff20000002f54000012e43000015f06000008b50000013f06000011e2500000f504000017104000002a4000001760300001161400002cf40000010e14000001e2300000e40500000140100001350000001e50000000ef03000018503000000f6000000fe6500000e502000011e14000021f6000002be3000000db5000000ce4300000be04000008b6000000b604000010e5300002a60600002ae04000016e5300000ee6300000fe1400002c35000001750300000d405000003e30000008f50000015e61000014e53000013e21000021e3000000df0300002c50000002c73000000d50100002cb5000000ee42000016e43000018f61000000f65000012e51000004603000021a5000000be60000015e51000012f30000014e4300000ba6000001be30000013e5100000de62000008f60000021f2000003040000000cf1000000bf6000000bb60000017f24000003b10000015205000012e4100000c504000011e6500000de4100000f605000017606000011615000010e6400000be13000001f5200000ae1000001560500001862100000ce2500000fe25000000b5200001f100000011e15000009e3200000e500000012a4000000cf04000010e5400002ee5000000ee5300000010200000ce64000016402000002623000000e61000015e03000015f0500000fe15000000e5300001540300001440100001340300002de6000000fe04000008e13000021e1000001840000000ee43000001605000004e03000007e3200000b405000006e31000003100000012402000000e4100000040200000de5200000070300000b50100001a71000000a501000028e4000002ce4000000940500002fe23000015104000014102000017f6400001310400002ce60000000a5000001aa21000009503000011403000003f1000000be6400002ee5200000760400000de42000004e3100000b62100000e621000010402000003b5000001210300000c704000003e32000002e4000001860300002de63000009e6400000ce15000017400000027f4000000f40300000840500000be21000009603000016502000008703000007406000006a2100000640200000850100000ff05000027500000015503000014501000013503000011104000007503000009e0300000e40100000be5000000650300000ba5000000ce6500001370600001010300002da40000008e6200000540400001250200000161400000f104000007e04000013100000006e64000004405000011f03000005501000014f10000000b4000000cf05000000f54000004503000003500000008e41000016f6000000d403000008f0300000e102000007e5300002ce6300001150300001bf50000003503000006e53000015f24000005e52000010713000013f6400000160400000e100000012e2000001920400002f400000010502000004e64000030b60000008a5000000be5400000ae4200001920500000f50300002ef5100002be52000003e64000012b30000012f63000005e3100001ae5000001be20000003f50000030703000009e5400000d101000014e10000004e2300000c61300000c40300001960500002df62000010f20000002e3100000be2400000e501000009604000003e5300002a624000011f2400002d10100000f604000021e2000001bf10000009e04000010f13000027b60000028e5000002d400000008e50000008e5200000c70500000ff6400000c104000007e64000006e24000004f0400000d503000001100000028e60000016f50000010e2000000ef62000008e42000026e60000015f64000014f52000013f24000002405000007e54000005e42000011f60000014f30000006e5400002cf6100002ae24000004e54000002503000015603000001706000011721000016f6400002c10500000b403000012f5300000060100000c503000028623000003e1400002af06000015f2500001071500002bf51000013f65000005e3200000df6100000f705000002e6200002c34000002c505000026e30000011e05000009402000017605000004e24000030e0300002161000000cb2100002b10400002f60400002be10000011f64000012f6400001db60000003e5400002a72300000ff60000002e4300002b504000023b50000001e43000010f6300000b10100000a101000011b2100002ff04000010f4000000ea0600000ff2400000840300000cf2400001e704000009103000011f21000027b50000020100000007402000029e52000006621000028e23000029f1000000640100001170300001ae10000010f15000027e6100000ef52000004a2100001ff6000000ff6100002c40000001aa20000006b6000000ba2100001df5000000b503000005500000014e30000023f6000000120600000810100002af23000026e63000024500000025e63000001e0500000440100000ef6400000710300000140500002ef4000000610300000950200001960600000361200002a10600000340200000ee0600000df51000028721000001504000002e52000010b2000002df50000012a2000001f70300002a50600002ce3000000510100001d70400000f721000001e6100000410300000bf6100000df64000008a41000007703000008503000001624000002e42000020e60000006f60000007502000010e4000000310300000650100001af2000000120400000cf1400000160600000ee0500002a605000009f63000001e24000011f04000029f51000028f21000027f03000005e10000010a20000000603000005400000027f6300000cf2600002910300002810500000450100001640000001d500000000621000027105000014e20000008f6100002ae13000011b60000015404000014402000003502000013404000024e64000029503000007f03000028505000026f61000006f63000001f03000025f62000015400000010714000013e05000013f6100002750500001310600001be10000013400000000e31000024606000013f05000021b5000000e206000003b61000026102000012403000025104000028f40000024f06000002f10000001e0400000fb60000011605000012f61000012106000005f51000012f51000011e04000026502000004a50000025504000026100000004f63000001e5100000bf5100000af4100000eb62000010b40000011404000001621000003f6300001240000001ee60000023e30000010e30000011f2500001061500000ea21000009f53000010403000011f65000029e5000001df0300002ee40000002103000001e21000010f1400001010100000bf6200000f404000010f64000007705000029e4100002ff0300001af40000028e61000002b60000000405000013f03000027e2300000e60600000ff6500002de5000000f10600001150500002da2000000ff25000000f03000018e60000000503000009f6000002070400001050400002a60300000e40200002fe0600002a100000029104000008f5100002810600002af04000000e5000000f50500000ef6300000361300000e106000007f63000012e3000000ef53000026e5100002a400000006f2300002f206000025e52000000e62000011400000001500000024f6300000250100002bf10000010e15000027e0300000e503000024101000008f6400000e605000028f60000026105000010400000025105000005f4100000d40100002f60300000fe61000007f05000000e43000004e5000002ce50000006f6500000de50000006604000001f06000004f5300000df6200000d10600002450100000f50600000df5200000eb52000001403000020e03000003f13000021a4000000f40000000ee64000010a40000005f5300000d50200000e506000002f63000004f62000011f0500002350000000c40400001170400000ee54000020e04000000f40000003f65000029f54000028f2600000cf2500000c10200000cf15000020b6000002bf30000001104000027f6200000de64000019f0400000e400000003b6000000d506000006e0400000c505000024e23000000e5200000de54000026f65000025f65000028e3000000371500001e10000000ce2600000df13000001503000000e42000001a0600001150000001160400000c50200000ee03000028f5000001061000000ce16000024e05000010a3000002810400000b401000028400000008b1000002710400000da50000002f53000027e63000014f5000002c760000023e4000000bf6400000b10600001360500000770400000bf5400000a10500000af42000012e1000002740000000d40000000170500000940300000cf43000001f64000009f64000009106000017500000009f5400002610400000b504000026e6100000a502000025e62000002f64000029e40000002f60000001a04000026e53000025e53000001e0600002ef30000003f6000000950400000b500000010e1000000b100000012f50000002b30000008f1000000cf5400000040100000be62000024f62000007605000007403000008f62000008106000024e0400002df40000006403000026400000008f52000025e42000010f6000002540000002cf6000000b506000007f04000007100000007f64000006f64000006106000006f24000021f40000000b50000009e6000002db2000000be52000009a50000012a30000008502000023e6200001aa50000020f50000009506000005401000026e5000000750400002f60500000f500000006504000004403000005f5200000510500000c400000000103000009e50000005f4200000bf13000028b3000000af10000004f64000004106000004f54000021b60000003403000023f40000019e04000008e64000001603000003f6400000310600000550200001ae40000003f14000009f32000011705000007e05000008506000006e6500001af50000001f5400001fe03000004504000007500000006506000008e54000024105000024e63000021a30000006f0400000350400000bf41000004a6200000af21000007e65000024e2400002be20000006e25000026b30000000501000013621000005e53000022e6300002f100000001f6200000e603000008f13000004e62000009f43000005505000021e61000007f32000006260000021b20000006f31000004506000024e13000003e65000005e43000024405000005e40000029f30000004e5200000350600001ee03000020e2400000be65000007606000003e1500000e10100002d710000011100000023f61000008f2100001ef03000000f63000004f31000009e65000007f43000006f4300001fe61000023104000003a6000002df10000003f32000017f0300000240300002c750000023504000006a60000026b50000006660000005f2100000ea04000000e03000002f62000002106000002f52000008e65000004f4300002cf50000007e0600002460300000ee04000006e62000003f4300001af30000003a10000002502000022f62000015f04000024f04000010b60000021f6200000b400000009703000022105000000201000005e54000024400000015500000002f30000030f60000029f50000004e65000021104000002e6400000f10000001ee64000009f03000022505000001602000006e60000020f23000012b50000003e61000002506000023e51000000f5300001ff50000021504000030f03000003710000020105000009400000002e5400001de64000018a6000001ff63000003e60000023105000013e03000020505000026b60000026b40000008f4100002ae06000008000000000f64000002f3100001f102000007f53000007000000006f5300000600000001ab20000023e5000001a610000020f0300000840400000140400001f502000008b4000001bf30000007405000006405000001f61000001106000001f5100002ee30000022e02000001f05000018f03000005f31000005000000003e10000023f30000002f23000004f23000021e5200000400000002de40000028330000001501000005403000008400000003f53000003000000007e43000004402000006e43000020e6300000df6000001ce6200002110500000740000001ef63000006406000003405000021f30000008f4000000640000000e204000026e40000023f65000001e6200001e105000002e65000005e2100002010600001fe5300000150600000e60400000540500001df6300002bf40000004e43000006101000005f1000001e505000004b50000001e52000008713000004406000021a61000004f51000003e4300001d10200001db5000001f105000023e60000021a20000003406000028b21000003f1200000ce04000001f4300001d50200001ab40000004101000001e03000012710000004400000008b21000022f6000000310200001962100001ae6000001af60000003f52000021f6500001ae62000023103000023e61000001f14000023e52000017100000006f05000014f4000000340000001ee23000002f43000002000000020f2600001cf60000029e30000002404000023e4100001c10400002810000002340300000040300000361400001de5300000db60000004f5000001ff65000000f6200000010600002fe04000000f52000002340000001e6500001c504000019e2100001fb6000000c60400001510000001d10000001bf5100000ce05000022104000005f3000001d105000022e62000002b4000000050200002af05000002e23000010f50000022e03000015a2100002110300001b103000021e62000002406000003b30000002f51000021e5100001b503000012a61000000e64000022e52000020e23000022404000013603000020e6400000210100002ff06000000506000021e4200001af61000021403000000f50000002f41000000e5400001f10400001ce5000001fe6300001a10400001ef6200000250500001fe51000020e5300001d703000020f1000002cb3000002c740000001f2400000100000001f623000023f5400001a504000000f3100001c10500000c60500001df65000018e6100000cf0300000140200001fe2300001f404000019f2300001be41000019105000004100000000a40000000f23000013a21000017e2400000cf0600001b104000003f3000000ea05000023b60000001e1400001bf20000019500000019505000030100000001406000004b60000012a51000001f53000017f0600000ef0500001ee63000022f05000029f20000027e4000001ee2400001ae51000021f54000001723000000e65000015e06000019604000001103000012a4100001de6300001cf65000018e05000003a5000001a10500001ee53000001f2300001de54000020f6500001ef10000021e6000000c70300001ef6000000240000001fb52000027e50000001505000027f6000001ef5000001ff5200001de23000019e63000018f6300001df1000002db6000001bf5400000c706000010b5000000274000000450000000d50000000460400001810500002a60400001aa40000019106000019e0300001ab50000002f40000017f23000018505000004f6000001710100001c103000000f4300001ce60000000000000011e0300002762300002ee1000001ce5200002af0300002db3000001af6500001750100001fe40000019a2100002da3000000040400002fa0600002de2000001ef2500001ce40000003e5000001c40300001b10200001be5100002fe03000003a40000002a60000002a30000030e50000021a5100002cb4000000e205000001e13000018e23000000e23000019f0600001df52000000406000006703000016e60000019f26000005e30000027f50000004e04000000f51000005f40000008a60000015e2400001be31000010613000013e6400001b402000013e04000027b4000000371300002ae05000008a62000018e04000017e6300001a10300001ae6100000010100002710000001ae52000012e6300002c100000008e03000012f2000000d10000002c330000000f41000030b40
  | 8 => 0xe51000000f50000000103000000503000000e40000000104000000f54000000102000000e50000000e41000000e30000000402000000f43000000e10000000404000000501000000e52000000e31000000e42000000e32000000400000000101000000500000000f51000000f41000000f53000000401000000f52000000105000000f42000000502000000e53000000505000000e43000000f10000000f21000000e54000000f31000000000000000403000000e21000000405000000f40000000100000000f30000000504000000e20000000f32000000f20
  | _ => 0
def Z_I (s : ℕ) := bar 254 (Sgen 254 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 40 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 40 0 = true := h_4_0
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
theorem h_5_1500 : span (Z_I 5) 55 1500 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1555 0 = true := (@span_join (Z_I 5) 1500 0 55 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500)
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
theorem h_6_4350 : span (Z_I 6) 81 4350 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 4431 0 = true := (@span_join (Z_I 6) 4350 0 81 (@span_join (Z_I 6) 4200 0 150 (@span_join (Z_I 6) 4050 0 150 (@span_join (Z_I 6) 3900 0 150 (@span_join (Z_I 6) 3750 0 150 (@span_join (Z_I 6) 3600 0 150 (@span_join (Z_I 6) 3450 0 150 (@span_join (Z_I 6) 3300 0 150 (@span_join (Z_I 6) 3150 0 150 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150) h_6_3300) h_6_3450) h_6_3600) h_6_3750) h_6_3900) h_6_4050) h_6_4200) h_6_4350)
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
theorem h_7_1950 : span (Z_I 7) 23 1950 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1973 0 = true := (@span_join (Z_I 7) 1950 0 23 (@span_join (Z_I 7) 1800 0 150 (@span_join (Z_I 7) 1650 0 150 (@span_join (Z_I 7) 1500 0 150 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500) h_7_1650) h_7_1800) h_7_1950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 49 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 49 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 254 9 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (7 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [13, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 14]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78612__k10

theorem PEqualNP.Outside.V_meta_78612__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502429868160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78612__k10.upper, PEqualNP.Outside.V_meta_78612__k10.lower⟩
