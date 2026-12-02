import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_128214__k10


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

def rows_I : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 36, 36, 36, 36, 36, 36, 36, 36, 36, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 8, 9, 10, 17, 18, 24, 33, 34, 40, 8, 9, 11, 17, 19, 21, 33, 35, 37, 49, 8, 10, 11, 18, 19, 22, 34, 35, 38, 50, 9, 10, 11, 17, 18, 19, 23, 33, 34, 35, 39, 51, 8, 21, 22, 28, 37, 38, 9, 17, 21, 23, 33, 37, 39, 53, 10, 18, 22, 23, 34, 38, 39, 54, 11, 19, 21, 22, 23, 35, 37, 38, 39, 55, 8, 9, 10, 24, 28, 40, 60, 8, 9, 11, 21, 28, 37, 8, 10, 11, 22, 28, 38, 9, 10, 11, 23, 39, 8, 17, 18, 19, 21, 22, 24, 28, 49, 50, 56, 17, 18, 21, 22, 23, 24, 28, 53, 54, 60, 8, 9, 11, 17, 19, 21, 24, 28, 49, 56, 8, 10, 11, 18, 19, 22, 24, 28, 50, 56, 9, 10, 11, 17, 18, 19, 23, 24, 51, 9, 17, 21, 23, 24, 28, 53, 60, 10, 18, 22, 23, 24, 28, 54, 60, 11, 19, 21, 22, 23, 28, 55, 8, 33, 34, 35, 37, 38, 40, 49, 50, 56, 33, 34, 37, 38, 39, 40, 53, 54, 60, 8, 9, 11, 33, 35, 37, 40, 49, 56, 8, 10, 11, 34, 35, 38, 40, 50, 56, 9, 10, 11, 33, 34, 35, 39, 40, 51, 8, 28, 37, 38, 40, 56, 60, 9, 33, 37, 39, 40, 53, 60, 10, 34, 38, 39, 40, 54, 60, 11, 35, 37, 38, 39, 55, 17, 18, 24, 33, 34, 40, 49, 50, 51, 53, 54, 56, 60, 21, 22, 28, 37, 38, 49, 50, 53, 54, 55, 56, 60, 9, 17, 24, 33, 40, 49, 51, 53, 56, 60, 10, 18, 24, 34, 40, 50, 51, 54, 56, 60, 11, 19, 35, 49, 50, 51, 55, 56, 21, 28, 37, 49, 53, 55, 56, 60, 22, 28, 38, 50, 54, 55, 56, 60, 23, 39, 51, 53, 54, 55, 60]
def xs_I : List ℕ := [0x17901eb7880759548d27710bc25b428be2a9355c213eda0a27c4a91ae89702ddd23fd2eed253fe257f00ffff003ff0000007e03f80ff803fe00003f807fffc00ffc00001f03f01ff807f81ffe007fe00, 0x1b9e903b9d6201a9164bb5e2045d97c144d2596d3c22ec9f0288d22cf5c204eeffd224f76ff8944a7fff00ffffc000000007ffc000ffffc0000003fff807ffff00000001ffc001ffff8001fffff80000, 0x3ddbdba0501405cfd803cd9b271004020ee061f3b3b08050141ee0b0c71c50f73b3b3e44048120007fffff0000000fff0007ffffff0000001ff003fffff80000003ff001fffffffffffffe0000000000, 0x20616140e2b8ae0260901a3479a1e8f479048286c6c50f63d8f304c13aebff0040404900701c0793fffffffffffff0000007ffffffffffffe00003ffffffffffffc00001fffffe000000000000000000, 0x3efdfdfd7cdf37f3ff1e0c18314030180e0701fbfbfbf1fc7f1ffffe430c5887a3a38e8788e2381c7ffffffffffffffffff8000000000000000003fffffffffffffffffe000000000000000000000000, 0x3f7e7e7e7f1fc7fc7fe3efdfbe7e3f1f8ffffd0303020180601c0700841060f83c3c30f80f03c0e07ffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x2
  | 3 => 0x15
  | 4 => 0x104
  | 5 => 0x50b
  | 6 => 0x8da
  | 7 => 0x44c
  | 8 => 0x37
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0x91d9cbb14813720c
  | 3 => 0xfb5b6decf99c7340ec2dde56db16f8b7d8eab418b498b7f8ade74f8d96aaeb8b85c281d78431df7d7092faeb5b5c50ab4db88f2f4d0d74a332424c5920ccbc851245cefb103bc1f80b163a540896fc1200856589
  | 4 => 0xffc4c768ffb4399aff9da7b1fc7b471dfa5b3c08f7a091d7f711922df16eb783efd0d933efb398cdece17407eccfd89fec15b9f1eac3238eea56fc3fe7dc1676e576ebcce3f00dc0e2fb9733e04756ccddc4933adcca55e2dc491f90dada13e4d985b711d95e9b46d92e46c9d74097cbd729145bd693a7a7d22cc4dbd22a64c9d11dce4fce2728e9ce1e52c2cd3902b2cd34490ccc5610d6cbf4ed14cbc2e780cb92d639cb8e6a84cb3e7fb1c9febd50c73731ebc631a0dbc6041ad7c48b6deac35ffe43c1de3459c1a60bccc1a55396c089db22c04a5c3abf315272be18f25ebdcfaf28bdcbac0ebd07fde6ba15d15ab9bc3895b92d7822b86fd43eb7e97ccab4127afbb323a778b218955eb20234c4b1f5388bb1b9c498b12204c2b08ecdeeaf82f682af2715aeae2941aface0c3c3ac14d43babcbd52aa8003e48a7715ff9a71884e4a6e918f9a53db41da3769821a3739f19a275737ea2476861a18437fca0f1fe8fa0886db59b8e1b2c98a396e297f033da9757d16e961924c3948401ea93aac90f935110609319d8cb9297364891aea04990a07f7d904612368eaecb938cdac3e48c16665e8bbc954c8bb29a758ba12d8c8a718a17892be214890e5e6488ec21e0887cd39e87ac236286cae6ee86c8d3238690da0a854b70ea8431df7d841509e3825afd6682045da9810737cd8079c0167fe0179d7fd6ae8d7def52837cd13f4f7c52032b7bcedaab7b35dc3d7aeaf66e78abe12078663217784b57f3779f4aa67709ddf276a45b38749fcf19721452907189b8386e6c114a6d2faba96d0cd4c46c16ddd36bbbc42d6b4e7c3d6b4080fd6779b9156727665a66cbd89165cc7e0d653d03d963897a3d6229afcf615d61bd60917938605653425ef150955ba5b4605b84b26d5b48388a5aea7eff596ab6615960d73759434b16589a11b557e7f36e5783e8dd5566cda554d34a025473609b5411b8cf521a7d9351c039bc5197551351972e8f511f15854fed7df14e9dcaa04e7564d94e5ad6894e13d25b4afb7b3b47f0f44646c6b10d4418d56243221ce541ea3eb2419efe473f2513393eed1a203dc91f533c2926a73acc35e23a240a133a13030f39d28cb7393ba6e335b0b4ca353047ea34f84ed133921c53338a696230a79809308962fc2fad5e6b2e2d9fb92d799c292cae7c4c2c07a07c2bfc5b332b1dd9f2299d51042885da00284de0e726fb3c6d26b2ccba26aeb177257370c225571b24237b46a621954d6920671c851fb024891eccd44a1e3767961cf2e31a1cde81f11a40bb7a1a085ed019a001ff1904956b187c72f51797760c177ef560174e32d6155d21fa1535c48f14b5948814ab2ecb13b12800134fcb5212f2b4de1088ec82103365f00f9a9b5f0f0315aa0dfb356c0df4071b0d90fea90949138508e4760e0896fc12073c10fc0670127106028ba801365be400e6545a
  | 5 => 0xff8cb48bff860c25ff77602eff524c94ff1aefb6ff001592fe831887fe5f70eefe08d34cfe0378b2fdb3cd67fd91a17bfd767861fd75bc1dfd5b933efd548320fd21403ffd0b8d8afcf4725dfc948c75fc9231fefc78db1ffc761a75fc4f24b0fc2cd2e8fc0b94c4fbe01f29fb6983fbfb60d38dfab32bc2fa812ec0fa110d7efa07570afa000f78f9c3c080f9c16d9af9b34dc2f97d21d1f973f964f8f64984f8b23e53f8aae7c2f88328fff8729d06f86d06ebf86a086ef81df5c6f7f073fef7cb213bf7aa0093f783ae1ef763126cf7513117f7489c77f71412bcf70aa75ef6f1dfcef6d97861f6d38a05f6cc6146f6b11806f69aa15df6775a2df611d5f3f5de8be5f5bf6999f5877080f5615f49f4a36259f493e9b2f44a72fcf4212c1cf3e9336df3e46948f3ae665bf397bf26f3595837f32f54d4f32a2f1cf30554b1f2fe2ad1f27081ccf2535417f2364a9ff218b810f1f35cddf1e775abf1c2dfe7f1af9622f1a1d38af190c086f16eb783f16e9f24f16575f8f11bd59cf0ff3b18f0edcbcdf07af209f076d255ef94544bef389cb3ef1b9d76ee8288e5ee3e2d10ee30c99aee2e76b4ee1c2935ee14b6ceee07e05aedb225f1ed557697ed1f476decc7ff88ec9a5f4bec7a5181ec5e7026ec52d62fec15b9f1ec07d069ebd01b86eb8aff9beb460614eb07aa77eb04cfd2ead8b1c6ea9611e6ea7d32d6ea689909ea2c72b3ea2c60cde9f4681ee9d48295e9ba1a39e9347541e92ec6b2e8ee855ee8ed04d5e8d51d50e8c11259e8b96168e88f8ee4e88bda1ae7eb5d9ee780f5dfe7606685e753b392e7446a2fe741ee69e70c3029e6fdc938e698c4b3e6499882e6110da9e6068b34e5455157e5279b12e5183a11e498b342e48d7296e4000a6be3de703be37b2704e378d41ee366ca0ae35bb979e34ceb51e33d4714e2d13e03e2c2b852e2bb89eae28be90ee269a4d7e24ecab3e24009efe2266d51e203bfdce1fb820fe1f178b1e1db5037e1b83052e1a75744e11a78f0e1100483e0c7594fe0be8727e074d983e05803ebe05207e1e040bceee016095ddff808b5dfb11596dfa0bd56df99128adf37231cdf0d9b3cdecea5eddd81f2e3dd4d231add49fa34dd2d07d0dd2cd924dce62bb8dcb4755bdc9caf3adc97ac11dc75ef8adc644b0adc418a5fdc39f30fdc2316f2dc1c425adbf6e5c1dbedb123db418b8adb08949eda9cb54ada7e16c3da0b3f1cd972cb5ad96b8191d9487bc5d831a202d8169de5d7d81269d7d3d324d7adb9b5d785ac25d7331e69d729145bd70ad37dd69958dbd69414c7d642626ed5feffebd5bf36edd5672aaad56167e4d55e6411d54ef5c7d542661fd530e24dd5199a29d4e825d5d4a80b08d4a16009d49afb80d48dda1cd4659699d40ae2ebd3278ed9d31c91c8d2d9aabed2a1d5d4d263e786d22e4ba3d2250fded1de0bb0d17d2bd5d167f371d15334d2d0c59ffed0a2b530d0911717d0894b74d04ba992cfc8742dcf8f8e66cf7fc029cf71d470cec1cf66cde736ddcde5e895cdc733accd60d132cd34490ccd1e308ecc9e0ddbcc6e5a43cc431594cbd4e557cb873418cb6c9c95cb55a9eacb1c6bf5cb122200cb11497acaf46c4dcadbff75ca9064d6ca2f2735ca253dbcca0ed03dc9f208dac9c2e7a3c99567ebc96f48e4c92dd513c8df6b52c8d92432c8c044b7c7ef8b71c7ae8767c7a4861fc75316f5c72306dcc6f46b47c6be0d29c69d923cc678123fc64a461ec5e7050fc5e28e4dc5d3a8dec5b8cebac583ddb9c5704d2fc51c33bfc4987086c47a341cc413b379c3dedd8ac3dd3136c346bdd6c3037c3cc2ef4c8ec2ac5eccc2a894c9c275d18bc252f1afc22f44b3c1617dbdc14d3f81c11d3182c0f71c60c0f679f4c0cd4a3ac0c32564c0c3120cc08bfc6fc089db22c02b2a36bff08fdbbfcb3582bfa53615bf37aef3becfb796bec22eabbe45b11bbe223b53bdf67ebbbde5a095bda59834bd9cc60cbd5eb6a6bd53613abd3642d0bd16ca68bd0a68d1bca051f4bc8decc9bc4cb43cbbd98811bb94a388bb8f1903bb39674dbb2b0acabb2385d2bb228845ba9d2270b9c884d3b9893cd9b94eb939b9293af4b905c17cb8fa813fb8ccab73b8adf7c4b87935eab873a3fcb843abd0b834bf0eb7faad4ab7bb2547b774e6f2b75c55a8b74283b2b730ae4cb71f6060b6ec29ebb6d572f6b6d29150b69c4dcdb68695cfb653b7beb5e99494b5ca6a94b5c68010b563b5f4b52db509b5083a1ab4e72fdcb450e5ccb3b0cce5b37797c0b35a1410b2c8894ab1f7d90eb1eb915ab184fe15b12297ffb0d1cd19b08e4d3cb046912bb001aca2afdfee34afd0707eaf908eecaf8622d0af82f682af5283c2af263676aed39a43aebf75ddae90ed8fae699077ae62517cae4a1a06ae07fd2bad8da9a6ad678a59ad5c0ce1acee8618acee2066acc2946daca6b312aca4051dac75a9d1ac7128f8ac501355ac282e61ab52ed79aac575c2aac4277aaa9de6aba9fda1e5a9e43bdca9df2a91a995e75ba93f5c6ca9072f78a8090de8a7fe44aaa7da927da7aeb1f8a7a677e2a7800682a731f3d8a70fb2eca6dec8fba6ce4dfea6b0c1dda67d8da1a664e228a63368e3a5f2072fa50d3101a4decef4a4daec56a4c3f4d0a48cc64ca454fb9fa3fd7f27a3f7f4b8a3a1890ca3933f90a375eeb4a3680c12a3663c38a3611b6ca2ed8cd0a2c18ee7a2b1e7c3a2b01056a2970d9fa27e1df7a278e31da25b7598a1d705c4a1728bcba14ac574a133d0b1a0bd1c6fa071f442a0535b99a037bb769fd8b32e9fc6d8c49f68703f9f3130949f283a229f1b1c789eff1e4c9ec313739e8c8c4c9e7ec60a9e4c33ab9e02f0759deb7aea9dab891f9da8058b9d9e2dad9d9a447f9d948f3e9cea36719cd07d829ca036af9c7b860f9c7215eb9baf3f929b8149229b7cbc069b3c64999ae829249acb46e39aab0ac999283c3c98dd9cfa98dd199f98b7c6f698a396e2987fcddd9834610a97fae9d997df5c0397bc8d51979138df977b61559777d26897564dbb9755fa25972eb73397278db096fc6e6096c4fa8a968a86059683fd8b965314cb960779d995c4053a959104d2958c36a9957f45ce9573a4f0950b770594963325945325d79445bc48940e2b8393cd8c4793b1e7b99396911593931dfc9364d4b4934d4ddf928fbf909233cb8791c7c1a791c56ec19188038390f35dd590c7197090b63f7a9022c849901833b98f7a191d8f76e3828f6713938f6004f28f28c4938f27bc318f2235ad8f1fd52e8ef054dd8e9ea2848e6df7c88e4c862a8e49d74a8e45a52f8e38aea08e276bb68dc36ac08d81af5c8d4a22b98d24d0108cea1a328ce9a00c8c62e6418c2c94428be4db828b9decd68b976b5a8b5901298af78f1f8ae446b48abd3dfa8aab8c3b8aa167d68a6be88b8a5e5a888a3a4bc68a295ac68a1c76af89f9a80589e791a889b39749899019b28970096588c9370688a7e9a888a3f2068830ad6d8828d39b87d6adef87d2f65887cda3ec8717a0a586f2b18686e1f4b186b773fd86a0d4a185bb65ce85724844854b337b84b08daf84a9d7358448efeb840bd19083ce9f7183ac8ce3838f00c28361dbfd83563ca78324874982dfa2c082cd4b8782a493498294802382821caf8281880e827fe5b5825afd668233a91a8207987981fd22eb819ae8cc8151a596812f38ec8126a41b80c3d1318071b186804580778041ec898019b5537fe0179d7fc60a437f9cbdda7f7d23d57eb31e597e7aa2ec7e5e25477e5d6e7b7e150ed07e067eee7df6f9ec7db3ec9e7d9deaf17d10485a7ce80e7b7cc59b7b7ca215e57c6b0e117c5359817c3b228b7b9cb6b37b6acb317b28886e7a681e547a0947567968bf19795de41d7917017b78cffd4d78c7da5a78a697b47884dab0785f8807784b57f377ff694b77dc9e917794716977243187771f93797712936e7683bacf7679ea4676636b3f7637c24a763247167629e8cc760ec2fc7530eaa7752600c97513235e751067ad74ea2cdf74d104f474bb9e3474b41106749c0a06747ace5474204381739b128d72e0e78972ca779572aee1f5722a7a267221a9fc7208b06f71db8c9871ac870971a60dbc7189b8387172091a710bb9e3707385316faf516a6f120a6c6e8058ce6e5ab2246e273b1b6d5a0d906d218bff6d1d9b506d142c0a6c701c3f6c6e9ff06c5fb4ce6c5858026c35f45e6b00c23a6af561906ac0a0af6aa4cb646a5ead8d6a4bf8b86a29180a69e13e2b697dfd1c685945026814d4ff67aec3d867ad9069679eadd96775d59767746f5c66fc147066c5d08d6674dc53661d4ce765f5663d65e9e9bc65dd01c265b3d00f655523d4653d03d96504ecd364e8705864bba99d648eb7a964721953639846bf6397a4d0637f1386636582d962b03778619405156188049c6170251c61547f9b6101cbcf60d8f47460a6e6a060a009826019f4a4601972976002c62e5fef28ce5fec72dc5f6f32a25f10119a5ed5773f5e7830355e6c21735e4e47455e4af3a65dda8ac35d82b7f55d6ac5135d2034e65cffa6c05cd861295cb1f62c5c4671da5c37e4b95c2548745c1d2afa5c105dde5bf51e6d5be5324b5bad39325b9212cb5b84b2895b0e9d995afe75705af34db55ad646c35a73295b5a69895d5a4c05ad5a3345da59ba7ae7595140a85943491358e9caab58df226d58a654f857d8278d57d28bf357349b91570b1ab956f9ffe456564b1156192cb65596d226556d204b555297c3554d67fb54e3cdd354de8efc54da70cd5490cd09545a6f0454597bf6543bd53453dd893853cc1a645398a4af538fc405534204f25331d170532b6997532786f9532581745300ceb052b7cf9f529210c4525c6e60525854fe524793dd5244df1651c039bc51b7675f51af43d950fe826650ea843c50b37af4508e4e53508a341450523b65503e7a8b502d081b502697544fbf266e4f985ccc4f9059a14f4fb2704f4ab0834f3ded474ef719be4eb9cb7d4e302e4f4e297fd74df380854db3702f4dab878e4d67b71b4d35e3944d1ce95d4d1a39334ce245214c736cf34c0e27cf4bfc09494b3945f24b18539e4b057a004b016b454aed22d24ae2cef34ac5b4004a9542b14a6292964a4ac9914a0cc47149fbda3549e8bde949a3d9604988ff3c4932bbaa492842b4491b20764912d7f948c7781e48b8b62448250ad947ddf90447d042b447ba788a47af0e0c4791f147472a379d46ff19de46fb098146cdc8a74694eeb64680fbad46645f364615160445d4917e45a86db345578d56446049e8445465964454147c4421a377441f15d04418d56243cc6f3b43bcbb8a43940ca14372ebcc42c828a1429bd2f9427a15a1427379544259d8f2420e129241e32bb841c0fbbf4199e882418c2177410b309f40ff798d40f67a8e40b8f103407c4ce64075e3b5404778333fc81c303fa64f0c3f9e83e23f98ea3a3f71bf7a3f5128153f2513393f13b4133eed1a203ee41b913ecaf5173eb7d2ab3e94b3fa3e6d52f23e35a97a3d8380e83d7a2abf3d5d66c23d4d36673d3e4fff3d0579e23d051f383cf96b763ce35a513cd491223cb835343ca023673c9c08243c9920e03c94ce4d3c884dc03c4977483c2dd78e3bc4ec0b3b8cf35c3b4517743b2141143ac10ed63aa1eac03a5bf2973a56c6513a4f089e3a2cd82839960fc8398330bd39605e83394ecb56394a2751390718f438f553cb38d35d5238cd530238b7605e389a9abe388c1eea3875f56938650da33824fb9637dcb45537c538c537c4730b379aaaf8370a255636c87de2367a6e0235f8bfa335b36fcd359648fe3583fdf23548cd013542e5b2351ee8c4351c16d934f0ac76347038483402301533eb3f6533921c533373db75334a5f41330260d332a88fc131cf208131b0040f3195a117315eecea315d848c313eba51312c3d6330e11ac630bbc81d30a79809309df3063064d248305bd0482ff5b57d2fe417642fcb1dcc2f7bd38f2f668b282f3e640c2f0426742ef6d7022ee5ae582e8e872c2e8c9fc02e812a1a2e268eb62e17b06c2dd67c542db4cd982d991cfc2d6c4c0d2c92b3202c317c252c28ef682ba3ca5a2b8b4b5a2b3572222b1dd9f22b1c8a472b0104582ae107032adc6bca2aa493a72aa126342a9885782a80f25f2a5a594d2a4dceff2a37ccae29ca2d4029783e0929259ab728f31b3e28e22b8828cca511289f0bc628747ada28240e9d27b9c94c27a18c5b273772142714cd46270b70ab26ec4f7726cc121226c6fcce26b2ccba266a059b2641aff92629ecd3261e3a3125e5416a2598c4ea25870840254f601825338ff62514024d24e01b5324db4cf82499bbdd2472effb2430acbb23e54a4e23c6d6e1238d53eb235d02502330318322e54b7922bbc2ce22ae75ab22aa22a3225cbcce2221d6b2221e330a21d6f0e321d6bc3021210cdb20ef2977204ad0552043015f1f97db951f68d2af1f601b8e1f5854861eccd44a1e8b451b1e1010251da027961d9055ad1d0537261d0527d31cbce56f1cab65231c1c08231bd75a3e1bba6d341b8bc98e1b73969e1aaeb9131a8d042a1a4430701a41e18d1a1c8ee41a085ed01a05ce0419bc693219af971f19683701194dd2cc19004d0518e308e618dc9a5618cdcbf718b5f5b21875b2ad184aabf5182b77a11816697f17ef4df317a0bf0117882673176c341c1715f1b81708685016cf9921169efd4416616fa2161ed5a215e9949215b7c13115638937151924fd14a2b1f0139893751327e5fb130e0a3e1302d84812c174a01256299311a3f53d10c107600ff9167d0fe09fb80fd23b6c0f675acf0f5464880f502b6e0f4c0d3d0f1c42690f06c69c0eaecdee0e60e1060e40e21a0e3e6fd10e3bc3710e2ed69a0dccf4180db7d3060db7c22a0daed7d90d4042c40cbdc9170c50fa7d0bc895d10baaee5a0b6a15080b3ca23b0aec1e3b0aade6a10a930c7d0a7574b20a4ce05309c24f260946c4520915aa44090fbb0a08d5d90808b91b4d085a902108495c3208306c6007f1a17307d7ea2b07baaaaf07646f1d075c0e35072e7dba07160b9306f4b7cb06cd40360682443b0670127105e9710a05dd4b0a05aae3f605469a87052afd2204eaec8104ea28b20490a8880402b75403ab3e7003aa50f703812317033f0f090333728302e4280202cecab902a709a7029ac097024d6ad402338dec020310a301e53f5201d679740185f42c011733b700bd33e400b4c97e004a8d99
  | 6 => 0xfffd6626ffc1d942ff965565ff6435faff0ee9c5ff001592fef4d64efedbdc0bfecd00aefeae6906fea6b815fe7d42adfe5bfaddfe3c94edfdd8b44bfdd0ff07fdc48dfdfdb67254fd6ce12cfd51a5aafd410a3ffd400791fd38786efcfe713cfce303e2fcdea66bfcd92f40fcacb390fc7a014ffc761a75fc2a32e4fc29c15cfc0bec45fbfe6456fbcfc843fbc0492ffbb299d0fb9bd8e3fb7aaf7dfb6983fbfb3452f9fb14f1bffb089fc3fb07d484faee6adcfadd7931fadcccc3facdfddafac983a8fab5e54dfab21200faa60356faa59c75fa8d9874fa8437f4fa303ebdfa117be4f9ed6118f9cbc6e8f9627f01f95420b7f94a5ed8f9491026f92a9dc1f9246a1cf907163bf8fb23fcf8e33604f8b00efff8a90ce5f8a8e097f89b3186f8888c5ff87d8218f83c2160f8343ee2f82d609cf812e958f7f11689f7f073fef7c8a6e4f7c59e09f79bd1bcf79162f2f78b9c05f78641eef73e35d5f71a27dcf71412bcf6fd5b30f6623030f6509217f603600af5e55f62f5de8be5f5d2e9c4f5b3cb5ef5b0973ff5ae0a73f59e6c43f58e1403f553d3b7f54b514af52479c9f51c28bff51b0b40f4cafb2ff4c0b0baf49f6a9ff48c1932f47adce1f4740794f470f368f44a72fcf43dbe86f4212c1cf41fe96ff3e9336df3db332cf3ab3f91f3798abff3620100f31a5e7df31a2fd1f318bdcaf302f29df2d38265f2a1cc08f2a1959ef28a05e7f282d5d8f251a1b7f22ee10cf22903d5f22186f6f2106d9ff2099907f1e43c6ef1aa25c7f1a471c2f1a022c9f18c3370f174904ef14020f3f12ee237f11b1365f0e80174f0a7894cf08a0bf7f06b6d70f069a783f05cf0abf0187f6feff895c9efcf9365ef9f992fef83e514ef475b45ef43d5adef35d272ef104bc9eef9aab1eeddcedaeeaf31e5ee7fe2b0ee770ab5ee28e6e2eddeda51edc56916edc129d1ed8c2c49ed6666cfed207516ecf82a2aec8d4927ec88933fec86af88ec816b74ec5e7026ebf8a51febf34b08ebde1e75ebd01b86eb68e72eeb5f2937eb5a7564eb5685fbeb4ebe91eb460614eb3c4c74eb1e38faeb0edb10eb0c9ae1eb06f0d6eb05f73feb04cfd2ead57c82ead10d5cea9611e6ea52ed46ea48f337ea414f2dea07567ce9f83998e9d29141e9cbf661e9a0309ae984bf70e96eaa02e961e568e95b899de8f9c750e8f1ed2ae8ee855ee8de6645e88f2c81e87da4ade8733065e8621388e8513e33e8315641e82b04b9e8195e62e7f2ff15e7de0974e7c693c3e7934e44e77b7126e76a8282e7628014e761e3ace7561e7de7554a1ee753b392e74b55a4e741ee69e7408b7fe72f350de6b2f6abe69032ede676a221e6443c98e61629efe6110da9e609c94ae5f2d77be5b94968e5a02973e57985f5e55f2b1de54d8d04e53bd50be532a7a8e528dd8ce4cd3ffde43d938ae423d5e3e40ca249e4000a6be3f17452e3d48d8ae3c08b92e3b4645fe38d2508e3883bdde366b3cbe34e27dfe33d4714e33c89c6e2e50a86e2d71b72e28b6488e279c66fe278edcce25bb0f0e24ecab3e23d53bee1feaea4e1d80e26e1b6d4cbe19d06e1e18b4a0ee1741bdfe159f342e1430097e13b030ee11a0fc1e10fe2b0e0d2230ee0872d8fe02d5b8cdfdab3fadfaf6ba0df82be98df78e805df4eebdedf4894c4df33b08bdf11479ddeccc1ffdec67adfdeac1811de735c88de3ab71ede14cce9dde7a7badd9e854ddd9e82f5dd9bf0fcdd8e64d3dd6db4c5dd406da2dd34d757dcda5186dcb4609ddca7bc4cdc66f63ddc644b0adc5da4fadc3b2f4ddc2316f2dbf0f4b6dbab3f93dba62567dba0ca65db797ec1db5a8c7edb118d6ddb05d02ddab62c2edaa0e7bada8f49a1da7e16c3da678ac9da5ce51eda44ef13da13804cda010a26d9f758b0d9e68f0fd9cc3437d9ba961ed95c7166d9341483d8fec1c9d8f0d2e9d8dca33bd8c8ab13d8b11135d8ae0728d895eb76d8853e15d8632838d82ab4c1d7fd5f5fd7bbf071d7a7c28dd78ea173d789ed76d783db5ad73a962ed72e02ffd729145bd7249a2cd70e7da2d6efbac9d6e7bab2d6e4730dd6e3d0a1d6b068b9d679531cd6451740d60b99a5d5f2aae6d5e714ebd5cdd84dd5baa051d5b88c2fd5928cc2d586e041d57fdb0dd573f701d56167e4d541326dd52505a0d4c9adf5d4af8558d49de73fd485176cd4743f1ed46fa1d7d455c717d44c431fd43307c8d41c74bad38a1cb9d3788ef6d35d71dfd3472e12d340b7e7d33058e8d32e2751d3099d36d2e7c092d2c60838d2c4016bd2bc5064d2b6b7c0d27b4376d2462423d23bad10d235c853d20fd0b5d1fa67a4d1a1e071d17da984d110dc7fd10fdef2d0f899f8d0c346dbd08a791dd037b6d2d035d6a1d02a0082cfe13182cfc8742dcfc79598cf475a40cf420029cf3c0fe6cf30ec79cf10090dceef1c56cee7d7eccebe1d04ceba0220ceb93bd9ceb7f820ceb41faacea16bc2ce7ce09cce67c86fce49fab7ce3219a6cde803f7cdb2f73ecdacd118cd8f100bcd623d9fcd49ac55cd1e04f9cd0cb70dcd0a34a1ccfbc602ccfaef7accf52591cccd5e09cc568a2acc3530aacc221492cbe7a8b4cbb7c141cbb3d6bdcb93b955cb8f74aacb5aba74cb3d0850cb2e8cefcaf590c7cad48689cad3d36fca27a96bc9a94506c98f64d3c966d224c964ee6dc95cdb82c95cda97c9103267c90a2d7ac8c64460c8c2d031c89182c4c8059c55c7e52fbbc7e044eac7d8f7fdc7b4372cc788de35c78594d4c776a650c7310a85c7031980c6ec3ddbc6bf23c6c6b568ecc67cd9cfc67ba3e9c67af618c64f0e8dc5bdc72bc5b8cebac57de599c573797dc5704d2fc55edd06c5214706c5138d23c511f302c4f54e15c4d619d1c4d55e34c4d0a1f6c4b582ddc4ae6645c4ae423cc3f13196c3975f93c373f1e8c3696e58c354e106c2ef4c8ec2e53526c2dbdcc5c2db7713c2afeb1ac2a47f9fc2a31765c263007ec259f771c23d6a02c22d4943c22bcbe9c21a13f0c20ecdefc1f2bc24c1e1bc48c1b89952c1a25fa5c17fcf37c15f7500c12d62ddc1088954c0fca821c0f4588cc0cfb337c0c517e4c0b2cc6fc0a239c4c09eca77c08b3d58c06e433bc0508190c0361434bfeaf892bfcc813ebfba98b9bfaa116abf9b9609bf833e08bf7c9d79bf7206d5bf6787c0bf572cb1bf525e17bf40dc89bf0bf38bbf0555f5bee0a1d4be742e4ebe4f67c6be45b11bbe1941f3be0d2d9bbe0ae486bdf6bcf0bdeb9b57bdc7e92abdc668f7bdb505e5bdb061f3bd9cc60cbd7d3b81bd7a1459bd6d5d2fbd53613abd405f82bd354430bd2b46cebcfe9496bcdc9868bcd955bdbccc1fa8bc9e188abc7b67efbc5238d5bc432cf8bc288f51bc11e1c5bbd3fedfbbc73739bbbff28ebba625bfbb5c1ea1bb5b2e6bbb4bec9fbb1d5746bb18f603bb024d8fbafa87aebaf4e704bade704bbac64fa5ba8b5c73ba571736ba42524cb9f99684b9bca0efb993cc61b98edfb9b980963db9453522b942674eb9416007b93be3dfb9228bf7b91d1119b8fa813fb8f50634b8d046e2b8aee594b8a21b59b884644cb87f95b2b86b74a4b86639cab837009ab7e0fb02b7a84836b7a242d9b76b29dbb75c55a8b7381c21b721275eb6dae7e8b6baa480b6b2e8a3b6aa731cb6a9ff28b698d503b682f8a0b65f4aefb640b246b5d50870b5c609dbb5b42f71b59a6bf7b582db59b5637cfab555c6ecb508f3a6b4f09592b4ec74f9b4db4c55b4b06a20b48b39f3b4860172b479e2f9b46c1cb7b4682c5bb45a9c77b451fb0eb43b8067b4398a58b42476a4b3fd8828b3f04722b3c5f997b38b845ab389bd05b37797c0b364149ab35ac226b3164ab9b31070dab2eeef23b2e9d88ab2e4fe8db2d570e0b2c798ebb2b4171bb2b15e47b2ac0430b26bc27cb24e61a9b203da60b1f7d90eb1b791c6b1b15a70b1635651b1565237b15027f3b140967db13a7b2fb1345869b118b821b11344e9b102af4bb0bf8487b0b89d90b0986176b07eeadfb03bb0c4b02cfba8b024f3c6b00ae18fafe7dc1baf7312cfaf5069d3af0cefd9aedd9be3aed39a43aeca704caec42050aeb3c439aeab3ca1ae8cc4b8ae8aca63ae87e0b9ae858dd3adf4efc2ade84086adce55cbadcca976adb6d950adae6921ad765e8cad703cf5ad68b802ad678a59ad652915ad60be3bad43a468ad4350d2ad350ac6ad2b586cad1c0de0ad0de2ccace85948acba3ab6acb96d0eacb25137aca6b312aca409b4ac78e24aac6e069bac501355ac2732a5ac15dcbbac118552abdcf1bbab8c92b0ab8b5b7bab5ec196ab27ad9aab142857ab0fe7aaab03266cab02ec4daae4c961aae1461faad64e00aac575c2aabb8281aa913623aa8389d2aa7fbfa6aa7b9480aa73610caa6d1d87aa42118aaa407c84aa3312f5aa30aeb1aa3079feaa25a9bfaa1f6cf3aa01f51da9ff913ea9e87386a9cb8ef0a99f3e66a96f494ba9522b61a94e4ad9a8f50d3ba8c5e799a8914008a82d4326a7b51854a7b2c56ea77a08baa76e8b02a75d6132a70de3fca6fa6ad8a6d38a33a6a39627a648d6d0a63b1a67a618293ea5f310cca5ea137ba5e86c5fa5c94849a5546a40a51512dea50f8c5aa50d2bdba4ddab8aa4d883dea48bf931a45d43eea45b4e75a454e535a3f0eee5a3a8ab7aa36f0609a3377966a32d4d72a31bb2f9a308bbe5a2f8c68ba2ea4b2aa2de0867a2b1e7c3a2970d9fa28f91aaa26a71eba2503ceea219eff1a219eaefa1e05c79a1d38cfaa1d2322fa1cebe60a19f2637a193c1c2a18b4383a17b1b02a16013d1a14ac574a14657d6a130684ba0fdf2a6a0cf707ba0cbf0a2a0bd1c6fa09f4837a098e2e8a0956949a08744cfa0759e78a0720b04a070274da04f1fd4a04bb135a027a273a016044ca010e4329ff99bca9ff3a8379fe6feb29fc70ee79fc12af19fa0edf69f8c6ef49f88dbc39f68703f9f5d7cea9f33c5339f04daf59ef0689b9ed11c4a9e9148b39e90f7b19e69ba6d9e557ca09dee09f79de6c8399dc8f3229d97838b9cfdd0689cfca3899ce008339cddfb8b9ccf4b5e9cc4db619cab640e9c911c6f9c79fe779c4a9f519c464f189c3901389c235def9c14e7339bf3a1109bb9a2d69ba8bc7b9b67b39f9b62e5059b5f9ef19b5c96169b4714489b4510679b2fb0239ae829249ad52de29ac41d189aab0ac99a9de45c9a9a60d09a81cb259a6d5aab9a6b7c5c9a6019e69a43657b9a087fba9a00bdd799fed84799fdb30b99f9283d99e78a2499e715a599d79d7999a4b452997c576f994f32aa9948a2e299388223993704c9991bb37698f1000698e9211898d288df98baa23498a667d098972710986edebb985a999998321290982aea43982a017697be054f97883f799780c861977b61559775c4ff974b9a74973efc4397351a099713fac896daa52c96b7e0b096b276cf96b127de96a037609686f90b9680d32996804ec096626591965f08339643e7d096195c26960779d996070c009600cadc95f8d86595f8510295f15a6095b360f0957cc98194e389a694963325945325d7944b7bf49404ac289402657d93f3d59b93cda00093a1434b939fda0a938fa532938b419e937bb0c99364d4b493493a4d9345dc09932d532c92fea16f92fd9f0792bd6d57925ad8cb922879389226ae609212d5719208a9269202409491c7c1a791c56ec191aa4bf191a59fe691a4d1a991a2665991634508915821de91186d289101ee1c90e3cb6190e0629390b63f7a905575019006dd8a8ff69e038ff2bed58fbe2ceb8f9be12e8f8f9d2c8f8a43158f8911778f7b89598f6713938f5615c68f4933268f3c26e78f2347de8ec274ac8eb531078ea392ee8e9ea2848e7662bb8e72315d8e6cf0548e5471b18e5186578e4355018de9c3ad8de320578dce5fd48dc9f53e8dc967d48dc36ac08db5abfc8db4e8908da40de38d90c6ab8d81c8168d44aa4f8d404eba8d3592f78d23cbd78d0cea268cc022698c8e14398c6740f38c5c75228c50c1ec8c2518f78c19c5be8bfc19a98bfbbe498bd156758bbbdac88b007a0b8ae125708ad7838c8abef1208aa167b38a73ce838a6825018a3a4bc68a3037428a0d9a2e89d6653f89903497895009f48921f1b8891eda20890e874c889eb65f88213ae98817d0d387a39a568799ddb6875af2ec874b5c6c86fdabd886a15d3d8662ca9286544f3186088b1485f995b185cf79f0859577c6853a7b9484d7e25684971266848690bb8473f0e2846e7cf18435f4a9842b3605840bd19083e291ec83ca806b83a93001838f00c2838dfa2a8385ef9f834850eb830ee2ac830af1fd82f427ea82eb5a5182cb801d82c2a69382b07cf682aa08ce829aebc5825d72ec825bf69d82334fa681c1b10281b6c2c381a431c1814bb564813b82d380ee18e780ea02e880e2b83d80dce6d280922211805c6b5880394f657fd120797fce94d87f9ff8c57f3336347eefcb3c7ede29117ebdfe4e7e99b42a7e69fffc7e469baf7e150ed07dfab0b97de1ac667dbb1d1c7daecf077d7d871c7d632c447d56911d7d518e2b7d08e0897d05d77e7cefb60d7ce96b1d7cb3273a7c73ee817c606a437c5fa3207c53251f7c1f2a537becddc17be2bcea7bca586f7ba126bc7b94057d7b6acb317b427a817b205d327b0e66577af243807ac47a207aa9004a7aa74a8c7a5f70007a41337e7a18087679ea7e5979e053f879dc0f4d79d5ae2c7989a2f37975936f7952d986794f7ffd78f38d6b78ec594178eb09dc78dec5da78d83a25786f9b21780b372b77b36cc777755b49774ec20c7741d6487737a407772fafad7707f4df76f364ec76ef227c76e5b4d076c750f576943d4d768d602f762c9b09762949c87606c94475b6b89b757cd9787538d87e74fd684774ea2cdf74e0078074ded20674c9747274c2cdec749ec2b5746e21db743b9df274384a5374371c717426ac3a74204381741b97cb73ef0bce73edb79f73dc0e3373c7e1707390b5b47388bbcd73772a1573700ea2735e8da5735cc2dc7358d47473581bc0733b10a37329f370730d8b9372f79b0b72d7174a72cf994572c5b7d6725b54e97233b33872253b6672129f217208666a71fdb48b71e066c271daf8fe718e3314717f6978710cf4777104611d70facab270f2c30470ebcc1d70e0a46270ac233370a90a4a709da84a7087904f705e729f7059e6db7058c3c16fe7a60b6fe743fe6f94d7a46f65edfc6f609f986f3e97556f1b9b596efa7ac56eeb669f6ee3e7f86ed236876ecc791a6e6acb7c6e53c2ae6df6ac0d6de549b46dbfe2a06dbea1786d588e2e6ccf144a6c9d4c096c86969c6c7f45806c7a0d176c59c83e6c40b90d6c0566df6bc43cea6bae3b276bad8ecb6b92c6e96b8428d36b5a76f86b4b2f396b440d2f6b3fee706b3abea86b0d9e5d6b0bfa366af3f2e66aea06b76ae313b36acbe5a96ac802926aa30c3f6a99a4236a8d0b906a79568c6a13d1dc6a11ee2569e49fe669e13e2b69b971116969c256693e09456914dda668ee255d68db2af568bcaa7e68adbb5868a5264c68922f73687f67716876636f6866899a68635abe685c14e86849c50d6834ea8a67c1a4d46790bc146779eb266775d5976734089467077cb766f7e52266ebd91366e4d68c66de4de366d7dae966c5d08d66bbf94766b254f266b028b6664dfbde66491e4e661a5ec865e9e9bc65ac7d1b6585b379657cf544656df0a8653d091d650e35c8650b339064f66d0d64db5387643931d16401e0be63f538f763ea56af63e0d7326398de3b638c4c696376ae5b635d724e635be35a6346d43b6341b3e263410977633cd61463328e1663078fe062ea69ba62d8cba162d7d496626a67a46264fcef6242acd661fb7e7c61e95ff661e2bc6c615fcc27615663ea61269c9f61190e2a6118d30e6114338e6105aa4b6104c21860e4006a60d52c2460d3374360cbed5060b30aad60b3092860694bc6604fe9436038203e601f068d60042c695ff1bbf15fe930e25fa5bfd65f8847b35f7655e95f5f9e715f2012575f1599615f0877235ee65fa65ea60cd15ea34aca5e999f455e5a07945e4e47455e2e7e275e25885f5e1261865dcee8a25dbd99615da672525d4750285d3fb2335d2034e65d178e4a5cec708b5cd95f5b5cca77325cbf546c5cb984045c444b0f5c39bd645c026cb15c01e82e5bfae5435bd3d3255bc5176b5bc013105b949ed25b77f30f5b75899d5b5a1df85b44e4035af34db55a7e64ce5a56aa005a4da0955a4466825a41bc435a416b295a3345da5a2fcd105a0874f659b9c5e859aa1237594c3e28593dc2c7593c1fd159316404592de0c258e3094758d5061f58b0963c5872446258676c4e5860d001585547ee583a8f4d583a155b582232005818299357e51bd957e5177957d0826557ae526c57873f2f577978245771a7bb575772d45745d4bb5679ddc9563f7e245634cee05602c6a455fe12d055ec963b55d45c1a55ba8f055593a5b95592f32b553e7ec25536147b55010ac054b84bc454abf60054a52958549cd36754879f5154820aa7546e6524545cc70b545684815430bd105428c9595415e2ec53dd893853c3f3b553a89bfc5398a4af5396ccdf537498a35364e60c534abd6f532786f9530ad9ee52f275e552c4b8b5528224fa5275a46d52640654525b185d523bf1bc521b2e3b51c7f53f51b45942518327c051827f895177f38c5145612e51392925510e97c150fe826650f9075b50edec0850da652350ae658350a6c67e50494944503b01c15029359550124db04fe292b74fbf266e4facd4c84f8366754f5e7ef24f4db5304f377dfe4ee03ad04ebea5a74ebaa9af4e87f16b4e7d79134e634c164e15b7ba4e128c8d4e1252434e11aac04dec5c754dd909974dca0b024dbc06294db3dfde4da928eb4da493224da139d84d99f8984d885a7f4d7be72f4d71dcac4d67b71b4d3e1d1b4cda5dfc4ca1d03e4c9354dd4c9032254c3bf2a14c389b5d4c29e0164c18e41b4c0755f14bc3fa2e4baaca094b839fab4b4ea63e4b458c3a4b30898a4b303c5f4b096d864aed7c3c4ae3ef2d4ac7b4aa4a91be524a7a7f704a61e9294a5e80aa4a21179d49ff2b1949fbda3549d8961249cf28664988ff3c4972e75149613222493859904937b5ee491ccfdf48fa36a248efb78048e5ba424895e66e48664d0e4862180c485fc526484a4dae47ebdd4247d1ef2647c16218479d5abc47864f264782f7c44777e30847679015475095df474adb394744a0d4472a379d471eb4c24719941046f7ebc046ce71734694eeb64666b6f8465228f5463a2622462689b7461a4acb4608acb2460169f845f123e845b8747945692a3c4562cf484553e1d54538f8e9452cf021452bbab944f92b2444d8b9d644d7755f44c9da5844978394447bddd94479f66d446e80c7445e57154454147c4428ebc643e43e4843d5231b43cb880c43a22445439093d74344440e42c828a142ba8c5842890da34281392042808cb24245c3e8423514c741ec74ad41e32bb841ddb1b841d30b2941bf56e74199e88241912107411fab1341124905410b309f4109e0f440ee5b0540d667dd40d4a22b40ce5db040ba4bfe40b5cfa340aa06064091ea54408e7ce1406a8b4e403b25ac40201686401d21623fcea4c53fa3c16b3f791e333f13b4133f056b533eebb9a73ee071eb3ee053a23ecb56783ec75cc93e8c62733e6797bf3e42f3a53e3f41743e13b7f63df711f33de868d53dda5d883dc0ae073da71ff93d92be2d3d76a9b33d3218d23d24ba7c3d1c4c903cf8c7583cef11393cd9a6243ccffad63ccb97c23cbc8c923c812be63c6b40433c575c483c3de43a3c3ddd563c1873983c1743803be17e753bd298173bbbdf243baa410b3b822d9a3b745eed3b20e6a33b1d4aae3b0cbd0c3b0158fa3acd72003ac8a3a53aa627f53a9489dc3a3dc6f63a39ad953a2957273a26fee23a1df11839f6668239e6c39339d2a0fb3997c2e93979a862394a58fd3915e57638e3e0e238d2a22638b74fe438a9197b3875f569382a2e513826c5f3381f6c6e3814e559380f2d5f37f7a95e37dcb45537c4479037c412dd37b274c437a47bbe3739d05e371933b03712a003370e638836f469c2369ac426361fe1b93614bf0835fefb8735b5cab4358aa6dd358532423556295c35494fcb354843eb3545ab3335395e663535d1bf35170f20350dd60f35030e6334f1246f34af653534872f9c34789bc83422c72a341e13703410ca8533fd66d233f57b9f33c9f2e8337dac5a3358c2c13349118e333147d833218eb4330ca71d32f27e8032b29aff323037ae32095ed0320521963179203b3162d1023160ed4b314ca409313b05f03134c366312c3d633117f1bd30f7de0c30e11ac630d077f330bbc81d30a798093058027d3031871d302f383a302925c9301d9a212fa2f79a2f93e41d2f7bd38f2f558dae2f14ce102f12cc202f0640032eeda3b22edbbb452ed05f932ec9f1032ebb22a42eb852ea2e92780f2e8e872c2e636f9c2e63095a2e3d4e092e3802a22e379fc92def9d752deae2822de6b17c2d757d202d0348652cf5befd2ce9a07e2caa411a2ca0beca2c8c53f12c4ec64f2ba517de2b8d43872b8483442b50dfe42b4d3b742b20a4472b1b4cba2b190ac02b0f5cc32b0bb96b2b067baa2afbe2832ad2a0f02acf2c952ac698292aba99e62a616c8a2a37ccae29e113ad29908dbe295b27ef2922369728fb60eb28f02ef528cbb21528aecb4d28a3202b289ac955288b1c8a27c22e1227bcdfae27532b8f27463aa12740280e271cd146271a3d2d26fa7e8c26cc05cd261540d125cfda1c25cdf665259f18ce256e84f625522d162541bb352531fc2d24eba3bc24d543e224b86ae5249c249b246f78b9246d83d3244e37b3242e38c724291a1e23d62aa523d408f023ba4ac523adcd0623a529b3239c2e86237eb7df235d025023478a5a23310ee622f889b022ef435322e6eb9722ab1fc4229981ab229840a12286c349223e512a21b5b44421b357d921a7e223218b2f20211d6f1020ce00ea2080632a207b94902062cb5f2051c717203a37001faebd121f9890091f6728b91f5854861f4b827c1f341aff1f0300f11ea671fa1ea55e641e94d3e11e937ab81e5ea3891e5317581e36b2df1e1dc30d1e102bfc1e03acca1dfe8de31dd9aa531dcd62c31dc97c961da57c301d9d951f1d6026f21d5d60841d4b5cbf1d3e7cbb1d38bb2f1d1bd4671d07d26f1d04f2841ce4f25c1c8440211c8200501c74631c1c6f9ae81c642b391c2aca1b1bcaa1b71bc034a91ba9955d1b91fb511ae5d7681ad8432e1ac6a7ba1ac3a74d1a9eecec1a9bccb71a8249eb1a54e5451a507f4219fb388519f00e01199e2793195f552f19497f281936398c1921697318f4aae418ee040f18946054188817441875b2ad1874faeb186d126a1865c44118606c7f1829a31217d864dd17d295ff17c3d02117b23208175f7fa617505c57174e51f11746f2cf171a6a9d16e614fc16ccd8dc16a777e216a2202b169b4bdf16616fa2157362d71564b6e0153fa346150b235114ed6c4414e89daa14bca41414b5b9bc14b0931514a2b1f01461e213141dd2c5140ccead13f629fe13f1084013f0dee813d431d313c5d48113ba8b4b13a12419134bb9db12f2fded129eaafc128318991264b50c1263712712522fd912414f7b123d20d6123c7b62121a299a11e4726411b9f42f11b224bd118da41a1171fb9e1156daad11514b3e114aa8021135669d1122f4d9111aed22110a92131105c37910ef096a10e14b3310d6918310d1dc6b10d1345310cd9c3f10c1e67710aa219d10a0eed5107b3caa1056aad1105591dd104f92f00ff4adbc0fe09fb80fcca7550faf0a470faec44c0f9107080f6a78830f52e0820f4486d80f3a6ac40f1d1f130ee3a0360ed14ff40eaf21e00eac57380ea10a890e9f95050e983e740e8aa84e0e707fb10e6ba1300e5a5d9d0e575f200e3bc3710e3719450e309c300e2806f20de46b3d0dddcab00dd6c8290dcc5e490db877ed0d7c74170d78946c0d7842cc0d54f0f80d50691e0d35f3290d01696e0cc6cf130c9796db0c7223020c50e4130c4acf570c45b2fb0c01b5c40bf30cf50be294700be06e070bd9d1ab0bcbe2970b76cd560b4eb5fb0b294c500b27095a0aebf5e70a930c7d0a856de50a8441340a7a6c6a0a77df9d0a32fb140a0e82ce09fc139909d1bffa09cf8bd809c9c63309c1dd5e098515d80946aee9092b8a6a091e8f3d091cab86090fbb0a08fe329e08cb6f5908903a9d0873732608719d5608664e0508428a660840aac90806252b08060ec207d4cc5d07c4eee907bd29cf07b03699079cecd40798d8cb077e1738075630fd0752ccaa072445740718a54407160b9306fd91a206bc5908066ecca306597cd306517b7e063966d40631b21c061b91bd05bd01e205bbfe9605aea475056e423a052eef91046fdf97043bd0e104276e81041bcd660413d2a904020d8003ffb3b303f5370c03df8dce0342cd490316bbb3030c9e1f02d12cc002b5563a02a709a702a4225f0282793f027d57b30272e9e90270acfe0269e4ac0267a833025174570210008e0201778401fe41a601f5271b01e53f5201e3890201c1334601bd723801aa793d01a5307d0178564d013dfbbb01335cc60121bead00f2268400c0298200b247d500b0a25f0096309a0087705000836898006a898800568790002355a1
  | 7 => 0xfff4ad29ffb94d0eff8d8747ff72161dff4f3c15ff48e04afee71dfdfedbdc0bfe8633a2fe608712fe3155a9fde055c2fdcb6021fd4fd6c1fd410a3ffd1c8bbafc75011bfbfe6456fba6a015fb8d8020faee6adcfadcccc3faba96aafa2aea37fa194c1efa112c90f9ed6118f9decafff9a1bb0cf96ab28af9540a78f92a9dc1f8fa454cf8eb9c7df886cb0df83c2160f7c564d3f761728cf72859bbf6a88da4f674843cf5d2e9c4f5c80aa7f59cc24df56e263af5663eb2f54b514af53c428bf535eb71f5210738f50f691ff467e19ff43dbe86f3d4fe67f3afd9dbf38bdbfaf38947a9f37bbb80f37a3de1f3798abff3675c2bf35b0b72f3222e04f2c7a833f2b60a1af251a1b7f1a7136cf166d56ef147e32bf14020f3f0fee41af0b84778f0a382dbf06b6d70ef75e73bef49c813ef05b3fceeba86b6ee9b5dd5ee3dc896ee180b6eed95193aed774423ecdd1176ec326dedebbb2efaeb7436eeeb68e72eeb614daeeb4ebe91eb0edb10eab704a2eaa56689ea6195cbea431dc4ea09cb67e965e5a3e93484bfe91daf95e91b7dfee8b15818e8a9a711e8337ad0e82903bde7e7be51e7d55c50e78f371ee76b0031e7628014e6b09d88e6a054dae69eff6fe617572fe5b4ec45e4dc7303e4a69286e48ec26fe46a3749e4551f1ce4375164e3a04debe2f78b4ee2e84627e2cb7951e2bab4b6e1364e13e0c12a1ce0721a4cdfaf6ba0df7cbb80def78427deb39b0ddeb026dede5c8472ddf2f302ddda7e6edda18dd9dd8fd249dd5ee989dd1e6132dcf0702ddca2bf99dc469af2dba62567db817d63db4c33b3dad96105dac2b4e1da72e45ed9de8843d956c505d8e5ac6ad8dca33bd8d28bd3d8ae0728d8906e12d86176bbd7fc249cd7ea8683d7a7c28dd78fb652d76d25e4d74ccbadd6f5e001d6efbac9d6e441e8d6e1af39d6bd09e4d68c2124d63dd83dd62c3a24d6236ae1d5a7ef66d544835ed53fb4c4d52e3336d45b0fa1d43cbe73d41c74bad40698a0d32db62fd3189d7bd2c9ef15d2c6ac6ad1ff3872d1fa67a4d1c912b8d1c1558cd1937c6cd17da984d160fe1ad149754ed1488518d1462084d139434cd136e6ffd1284b6dd10aadf3d0efa43cd0b3a652d078b320cfe6ed31cfc060c9cfa9f79ccf81230ecf2fbdfbcf0a67c6cefac2dfcee7d7ecce8f7206ce237563cd588088cd49ac55ccc83e95cca7fb2dcc221492cbc25f1dcaf64a53caddec3fca73581fca558308ca47f324ca11cd51c9eaded5c966d224c964ee6dc94818d3c903a166c8dc45d0c8591929c827fa7ac7e52fbbc79eb11dc750acfec72ded2ac727d1dcc7060ecec6a89298c66c418cc5f8383cc5a696b5c4caf290c4a11ae6c4a0521ac3e84a56c3e2466fc3a42ffdc354e106c3226173c30c7962c2fb3979c2ef4c8ec2d5aff5c2a88b71c2a79163c28d6355c23d6a02c22bcbe9c2033368c1fedbffc178b228c1150447c1017f04c0f07d19c0f042fac0cfb337c0b2cc6fc09eca77c07e8cd0c06d1653c068eb2dc060b7b9c05a7434c02f6837c01e055ec01dd0abc00cc3a0c00c3292bfed6c84bfd5ca33bfa26c70bf572cb1bf3ba186bef2f731be1941f3bd8f8f8dbd675f67bd55c14ebd4ab7dfbd35bd8abd092303bc362d7dbc057febbbd76a28bbd5c30cb917ae13b8f61292b884644cb87f95b2b87ce857b807469eb76b29dbb76871afb75c55a8b7381c21b6eb4953b6bcc728b6aa731cb698d503b662f525b64c37c1b5fe3adfb5e0fee4b5b46594b5ae819eb54ad397b508f3a6b4860172b4682c5bb457111ab4457301b442d34db3d41ee6b3c280cdb3b649cfb3a4abb6b384da38b2eb2715b2e9d88ab2cb5238b27e731cb2675524b210b49cb2023de0b1e0f7bdb1a6f983b1772328b1635651b149ecc3b1326714b0c2848fb0986176b06f21d2b05ab158afee1484afe7dc1baf920affaede56b3aebfdf8cae847dbdae47f046adc842c4ad6e1f0ead68b802ad631bacad38f121ad2270b6acc7fbd9aca6b312ac8d8e0dac744fb8ac6da56dac6d4029ac4fbc3eac4a6227ac313e7dabe5a7afab6a202eab11d180aad814ebaa407c84aa13e124a9e87386a9baf6ada93690faa924f2e1a8c5e799a7f5ffd3a7ef9741a7b2c56ea792f693a78fbd06a7509bb5a6a39627a63b1a67a5f43437a5e86c5fa568e006a5546a40a53689d3a5297d94a524ebbaa4afcb59a463b968a45a4701a454e535a40b7b7ea3d71a5aa3d07704a3bdcaeaa3b6be81a3a23f3da37e1d58a33200fca32da567a32d4d72a2970d9fa249cbcfa2071c6ba2033d93a2018333a1d38cfaa1a93175a17e90ffa160bbe8a0cf707ba0ce7c1da0759e78a0612530a01d8defa00befd69f7d8b449f0f48659f0c30cd9efdaa4c9efbddf99dfcd6799d38b3199ceb02859be6ec5e9b27d2419ad52de29aab0ac99a8469139a73e7689a5bd39e9a3da62e99f9283d99e78a2499cfe899999686ae997c576f997b50d798e17e9798d8b0fe98affd40989dd3a39820a65397af07af9791886e96e1031396d7599596ca3d7f969c2e5f9649c20595208ce194cb7fbe94738bd99402657d93e8076693a873c9936addc99343e7ca92f6373692e0fbec92dd0cba924dc0f091f8f790915821de90b1d0cd902e8a2b901eacb78fd7d5068fc965fa8fc304d98f8f9d2c8f8a43158f76f9a08f485d8d8e4218f28df88dd88dc800088da0c3748d8a112e8d24fab48d1d065a8cb9ba7e8cb4a7a28c56ad428c16a0758ba40f488b262f2b8ad7838c8acc28b38ab6cb1f8a5b78888a0d9a2e89dc627b89c964e0896480c2894be452892867508919e75089174a1d8894be098848ab96882109e58817ffe98811a737880b4e4b87f5bd1787cdbd6f87c84fab87a39a56878821a4874b5c6c86fdabd886e8215f86d3f0ee869979e08687dbc7864bc94c863a2b3385d49aab854df64584d13ea58458222983e402ba83abf82582f6261f82bc6af782471eeb81f2bd8c819ae57881801d96813885e6813163dc80f950e380d75d6480d06a6080b5593f809062ec8066ad39800128897f97f3a87f5719037ec881a27e53e0477e496b957e150ed07d7d871c7d632c447d518e2b7ce53bcf7c3b528b7afb8c757ae3c3ba7ac8aa3479dc0f4d7989a2f37979a3167964050879342ae8792f0a8f792a2cc179188ea878c6224e78c52b437857be517852539c7838122177b36cc7776a099c7743ba97773920dc770664d777018a3b76efec2276d1571776c08df076b943fd76a05fd57656a27375f1831675df129e75931683754cf51e7538d87e7532637474d3b65374b398587486f5f2747557d97443ebf9741bd4d47413cb92740de6ae73f63b6573bc3f4f735e8da5732d08e072c6b60872acab19729b0d007231a1bc7227141171b26e18716549bc7162e04a7105512d70e0a46270d601fe706bbb7b6ff5cba36fecb7776f1ebab16f1b376f6ed05ff46e9dece96e5f9b0f6e276c086e0580406df6ac0d6dbea1786d332b686c59c83e6c2cd4d16ba7e5b26ba34a0b6b9647996b7ec4b96b4b2f396b2057d76b0d9e5d6b0282c06ac802926a994cad6a9928a96a87ae946a1620066a13d1dc6a0481ed6a0339996984238c6958f9d069523cb96914dda66829486967fdacb667c34fed67b54bec6732b7db67267fd266ebd91366d49eda66941d2b66168c4265ffa45d65cfe964659a2b75654bd59f64abfc54643931d163ffe33a63ff016d63c6604463a95cd66391e9cf6341097763328e1662d7d4966231680b6225f20a621736c3621453f162063ac8619820b66114338e6082c9eb607f14ff60571d32604f3fd6604bd757600e6e4a5fe930e25f603dfe5f0a268c5ee78d4f5ed310ef5eac93bf5dbf45d35d178e4a5d0c0b6f5cb984045c82c2c45c277ccf5c15deb65c13e0645bf7dcaf5b77f30f5b5025f55af34db55ae681d15ac4cc0c5ab731055a84da415a4badc25a416b295a2fcd105a16427359d194f559c7a3d759c279c859b8deb9595257cb59319abb5931640458a7e30558724462586e8fcd586de35f5843bec658331a9558226b7457d9cb5a57d0826557ccdc1e57cb086557c0921f57acad9457873f2f5769c6e0570ff4dd56de102a56a7a2ab56a3265056975cb35657e1fb55bbfb7255911818557bfd7f556674e054f2c20054d9105454b8ad2554b4b37654304a525415e2ec54010ea353d5bf8253c3f3b553b0304c538014da5364006053526247531f6f7f52bd518352a9e33f525b185d522b3ae7522b340351ced522516f84475145612e510aa15b50fe826650fa13b95081e089503b01c150270442500b47c54fe3bd2f4fd064234ebea5a74e634c164e1784fe4e141ca04e0cc31b4e023c064dfb25024de5000b4dd909974dca0b024d27270b4d1588f24c0d38664c0215b54bec52344b77fd8a4b36a6784b359a984b26b5134b0465cd4afb2cbc4a9cbbe24a7486494a2a4c9349fe213249e2d24c49d1eee849b749954946196e4936683b491e9e8548f9fdca481d8e5b47ebdd424705486a46ce717346bdcea0468250534645592a4626704f4624997a46167c7645813aca45692a3c450224bd450022cd44f396b044824d244454147c4450c6494424f67644004720439093d742d6f72b41ec74ad413a92214128f408410e7279410dfaf44108a3674106616d40f9101840bff79d3f7de46b3f0f8d443eb908c23df711f33de5b2d13daf84bf3daa365b3d98023d3d2d7ebb3d0a27f33d0793da3cb95c7a3c02977e3bf90bed3bb735343b8c6f7b3b3f83c33b1f52da3b0cbd0c3ad8fa693ad199243aa5c1923a5ada803a493c673a1df11839c15f9d3997c2e939762cf0396c0e8c395a7073394a58fd393b811738dc9a003885974e37a30af137a0ae86379538d03786c6cc377885cd3766adac363f1dc43545ab333538d92935208b9134af65353480d165344bfa363417dd8133ebe4903392d2dd338aebcc334ab7313338b36c332bd368332611dc32f24931326f56fd325181e63196ec0a317f51fe314ca409313b05f030b3fe6730b0fdfa30a49202307665b2306fa09830423bf22f8b7e402ee5043a2ee201912edb5abc2e63095a2e531aee2e4dc32c2d4cd6532d34497c2cba2f892c94ce8f2c88a28c2bd32ee32af879fe2aa9fac12a0b297229f8e40a29de5eed2932421428e0549a28b32c0728520bb928054c9927d1c91127c22e12279f7b6a277afac7275f524b2740280e273ea1eb271680a526dc601726bf331826be8b00268e4582267ca769263ce99d25cdf6652531dd852527c17124bea6a1249c788d248eac71248e61362477fefb2458f7dd24291a1e23d1c1ea2369cac4232eebb522f41ea32284ed88225f79af2240d37822382604223309a8222bc2ae21ef0c7121e5859e21e063a221642403216258f72114600720d94c9420ae28412080632a207197e11f3d76c51eeb894b1eb8c6061ea55e641e60c9d31daa807c1d862f781ceae84f1c5c23501c3ed22b1baa588f1ac6a7ba1a9eecec1a14c52e1a03271519cce47b19722afb18946054186fcfec186aae6018606c7f185e03ab183ecb0417eb985317d295ff17ae89f3179cebda1792872a169f9e821674c6fd14ed6c4414e22d00146a995f1449518f1438b79b143412e713f0dee813be55b9135a37de1325cf2012d05a94129a0a42129308db1267580112637127122a8bba121789961217180e1212497411f942f711bd1ef511b0fa7211ad9fe1118da41a1168062f1156daad10fddd9d10dbc18e10cacfe310ca237510bb583910bb548c10b6da5a109f68b210718ea61039a9d60ffed2960f90d02e0f0c9ac70e9663970e8888380e75e3110e309c300e00400a0db2f4bb0d01696e0cb8f3720c7223020bf30cf50bcbe2970bc040760baea25d0b412a690b2f8c500b097f710ab039510aae076c0a796fe40a615e460a5e4a1a0a2b15380a0d40210966e171094f57b20906147c0829064507bf37470798d8cb0791c87407798a2206d69aca06d558260694dffe066ecca30605d62105bcea1705ab4bfe05713bc60558fc0c0534b1f704e7016304735ffc046d396204229f2b037982fb0353bd81031c0d29027d57b301e53f5201cb752701bd723801b9d70e0198027c01563de00116625200f34df100f2268400836898003649e9
  | 8 => 0xfd4fd6c1ee9b5dd5ed95193aecdd1176e7e7be51d8dca33bd6bd09e4d40698a0cd49ac55caf64a53ca73581fca558308bfd5ca33bbd5c30cb884644cb6bcc728b09861769d38b3199ceb02859402657d8fc965fa8da0c3748b262f2b894be45282471eeb813885e680b5593f78c52b4377b36cc770e0a4626a03399966ebd91364abfc5463c660445af34db55a416b295a2fcd1057d9cb5a50fa13b9500b47c547ebdd423d2d7ebb30b3fe672e4dc32c277afac7225f79af21e063a21c5c2350186aae60118da41a10ca23750bc040760a2b15380966e17101563de0
  | 9 => 0x70e0a462
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0xe301000007212
  | 3 => 0x56120000aa20200008c10200008cb0100005c3300000622210000582210000051000000312100000002100000051020000057100000ac3200000652030000693310000ed20200008c100000013220000023220000005000000084231
  | 4 => 0x33d2240000713130002036120000ada1200013d33100022a22400001c61200002233200001c10200034332300000c3430001577320000073320001a3a3200027f10300013b7310001fd21300004c2420000ec2030002511010002902210000152020000f472100023d20400013b62300012f33100003134100002f3300000082020002c320400015710200014433200009c31200011823100005c33000013b10100008c23200028e3230002372030000f4b100003073410004a63400000ea32000025110300001cb120000a93410002683230004af10000021721300001f3320000f410100004b3400000562210002d13420002092120002022020002002030001a3100000074a300001f42210001a31010001ef2420001f633000013b7200001d220300000430200025110000011a3420002726030005043300003d234000029532000000532100001c7200001a31030000871000000a92320001a92230000c23200000a124100020361000013910300003c34100017a2300001a31020004df2300000c434200027210000016c2200000ba3420000f410300002322000027270200013f30300008763100001c1000002013410001ff32300007a34300011520300010c2100001391010000ca1010000ad1030001382040000f1210000087632000272a0200013f2130000eb20200010b23100013e3310001577020001252140001c8342000251b2000008710200013962300012e3300000ca2100000c82400000d43010000741030001a43410001473310000af2210000273420000a122000001734200003d30300043930200008710300009123000008b2100000ad1020000642400000862100000de21000008322000007b22000006e21000000023200001c1030000ad1000003b6b0200005321000007410200007923200032a20300010d3230000ada0200003e2100001033420000f831000003123000002d2100000282310000d4212000074b1000001a22000005633000010c232000203b120000052300002f8b1300023d2030000ad60300008710100007832000009c3020001333400000532420004af6030000a534100022e7100000293130000877100000263200000943400000a9331000203102000157a300003d233000001c6230004ae2030001ce21300005120200000423200027fb120000553410000ca61000000d3020000e610000004634100017b3130004572200003f761300009432000008e20200001c6130000f4a2000013bb230000ad1010000792010001c334000000330200020362000042321300013b7300001571030001513430004afa020001653400000ca0000003f710100013b1030000741010003fb2130000ad0000001263430000d62040003f320100013962000013971000019b32000027034000001b2230004222040000f41020004a03400000ec23200007400000022e1010003b42020000993020001953310000d134300004f3030000e334000007123000001c1010000c333200039921300007132000039d30300004221200009220300013820300044e3410003792040002721010003cf3200001c234000024b21200036720200002f21300001c00000035a2010002a23420000caa10
  | 5 => 0x20a3010000d43540000d33430000d23430005961020000d034300076fe200004caa0100008f2310000cb1020000c13540000c825200006c30300048b35200018cb4000069410400003cb1300065c3100004a16230002e47300005021040005d51020000323020000b73410000b63420001a0e020006043520000b03430004f61020004be61400029332300030025000009b33100009f2510004e9103000097343000502b310000953320002bf100000090341000020b4300008a34300008832300076f5000000863130000853410002c9330000013b4200007c33200031b7300006042050000773430000592130000763130000753320008667040003ac34000007434300028e3500006d72050002bf6410003a710100060862300055d2030000693310004be1040007ee1000000673540003e920500031b62300042923200005d33200026822000005b3320004be7120000573430000563420000533430006d72040000b430200058610300005210200004a3240004a11040000483320001a6b030000473430000443540000207310004ca6200000413240001a0b020001a172300003f31300042f3520005021020002876400004a172400003c10300051020400080525000012a33000002e3410000e9a300004e910400002b34300026b6310000293320000273430005083140000253540000233430000213540001a67310000193430003e422100038a1000001a633100001434300001033200000d34300000b33200033f1010000093430002231000000033310000023230007991000004be1010002b52050004de2020008b21010002456200003e935300051d1020000313340002a221500012d3400005861000001e03140004beb1200023963100051b2410004c72030002ce34000002a3230003052300000293120003d73540004bea120004f61000004b62030000223340001613500001a6a410007b22050004f61010000db3300000593300000083230006b92300004e91010004e810300032522400010f25100016a10000034d2230001db61200045c2050004a9340000284a430004dd10300046b24200088d3240001a04020001b631300031b7310002e410000051b324000235b320004a16240004d21020003a535200079d3040006947420004811040004983130002e110100064f34000026a35000047d10200083525100025620400069e72100003131400048c2030001db64200023b2050004f03140004832020005492400003bd2410000503520001e135100037b35200077635000040c3500004f23230000bc351000502634000013b4000040610400011d3510004a11010004543500004f66320005011010001bb31200016c3140001a17300004e96230004061000005c1323000223a210001c83510002c02040001a16200002b52030004dd10100016a2100004d263400048c2420006e472000028410200031b10000048110100044622400021221300058733000022631400047d10300058064000062174300061a35000044020300031b7210002dc61000052c3500003313520000d83500006946030004f610400038362400055e204000070352000799b130000963500004a16340004e810400062e31000041110300011c35000058f35100058c35100031135100042120500016730200009aa0200001633000039210400038a1030004c73420003831040002af3130001183240004062030002582040003921000001b82410002ed3530001073310001a050200035f3300004bf2400001a16130003831010005373500003eb20200007a3120003f431400054571200054b3510003e52240004a110200009f23000030f34000038ab0200053d3230002cc3520003bd25100007e3410002c43520000983410001986100002be35200031b6240002693120004f6b0300041110000033670400012464000033f61000076fe300004061030001233130007991030000e131000033610300016a62300024b33000024e24100029c3510001a0e0100047d10400030f3500000201020006907040002877130000d933100038310200031b1040003837200005743300002a3a3200076a3310007693420002e4624000266a020000463310000e910100039220200003c1000002773510002e631300011c3300001392310001a11000002ef35100007833000037d2020007fd2300001a610100066c3040000b93030001f52500000137200003803130002a3b320004be7100000982200004116240006772040002e41040002e110300068e210000235a0300013f3500002dc1020001b422500040610200005f3230003361040002be2510003921020002e41010002ca1030007263310001cf21000038a10100034822000038a74000022b3520005d13020002bf1020001e2a210000182230001a16210007173420002243520004f67400007eeb0200009a64000031b10200021f35100033722400050272100004e3230002183410002a31040000846400003313040004e87420005b735000060b30400009a1020003a834000038d20400006372100076ff100000636400005373300001b534100019c2200002e41020002e11040003902050001162230002dc1030003442300001db34100060420400026b10200004c3020001d535100026610400038a62300045f3520002f223000003c6200002f73250002ca1020000ae3300001c83520006cd3130002b025100001c2010002af2130006be3020000b935000024d1020002bf10300059b30200008e2210002451040005d56030001113500004e910000023d1030002391040004ce2500001aa3520007eeb0300019f3530006983240001a0f230005433500002ef3130001a0e210002231040000bc34100001b21000040662400038a10400003734200023510000028410400012f3510005967400002dc10000033662300076d3410001b535100033fb1000028f2030001e133100026b1040001a16230000b43420006941000001a6a310001a0f0200017535200015b23200040335100003321200065f34300016f353000284b400002f72350002bf1010002e535100065631300024d10300002232400064d3240002e17010001db1030005f12500000083030002451010008792050002a310100047d7400001593520000d623500023960400023d10200023910200005f3130001a16140008af2500001e210200049c2150001a6b31000799b0300045533000086473000014c35100028e3400002871000002e4634000223102000284103000013a410002dc6420000013100001a610400026b1010001a31040001a11040001a01030004a110000050b7400000ce35100021e230000745205000690b41000222212000020b4200030935100028935000042620400016a6240001a17240005e3231000020a020003953120001a0e310000f82210000d43300000352300000bf2020000ae3210001143510002a36340000ae22000009c30200009a1010001a17200002a3b420005c234300023d10000031b72000011b32000023910100058735000016a1040001732030001c333000037c240000545b1300022310100023f3230006cb3120000d5603000730a100002bf10400019810100016a1010001cf2300003b13040005a83310005a734300042130200001310000006435100021f3040001c52400007f064200026663400026133000005f21000026b7300001a31020001a11010002ce3500005433030000612140005903240001981020002b024100005121000013d10400018c10400048d3500000292320002113510004066030001b03050002263240001cd3010000bd3520002a3a420003bc3510000b93510002871040001db10200021f3140000ac3530001992020005653130002a22140001962020003773300003ff20500064221000030b32300055b31300026b10300022363400016a10200054d3240003112500003002300001bb2430004cab420005432510001f432300016c2030007b22020001742310002c13500002841000002e47200001a61020000653530001682020001a31000008483030000a520300016d3030001a01010002553030004cab4000086410000023d10400023910300019810000022f2310000932410000503540001cd31400018c10100004e35200076f72000013d1020001a05030000c022100015220200021f3500005003240000d510300001b212000084b310003926020004fb3420000e910300023d61300014323000023b2040000d57230003836100000b83500001943520002a13500000c622100038c2150004dc3320004da3420004d133100027735000064f3500001a663400029c2500003bf3500001a36340001232100001a06230004ca10200009a1030001db1040001182130001986340001162100002743230004b13430001c335000008410200018c62300026f3520004ac3430000ae331000545b120004a834200013d1000000073410008a53400001a0f0300047d1000000f53030004a23430001523340002553500002bf7430000d510400078db210004963320004402200000ed21000016a6340001593240004972210000e92300002b62410000521030000df2100000d621000003c104000385302000223b020003831000000e97100004793310002877430007cea200000932510001743510005873400001672030000d510000013d634000411b320001642510000841030000ae2210002162350000e91000000131030000592200004583430000d510100039020400034930200008921000011833400048b3500000372430000b921000052730400011832000044334300008230300044233200044131400043e35400076f10000023d7420004ce23000023973200030b34000043732400006123000009833100003c101000063b320007452040000526200004243430007eea020004223140000ed32300004622000041a3430001bb2230006653300000e96240001a17100000841000003a7b4300027733000002010400040d34300041161000007d2320000131040004093430002213410002391000003f93430000a930200018935100013d1010001863510000631000003ef343000063b210006b22150003ec31300002d3240000222130002a31000003e834100001b23000012d3200001db7410000073210002992050000882030000592400000a634000008221300007e2040001de33100056b6140003a77300003cf3230002983500004e97040003ca3430002c82500008046030005bb3500005457320000d510200023d1010000f63510003b73430001a31010004bea320000733410002661000003952030000201000000593140000ca2100000ae2100001246420000131010007862100003a7103000149353000336b420000583340002a52230003a234300033723000015523100039731400007a3020001b63410002847020002843020000b833000077234000001534300006374200005262300052121000064221500086410100002d23400038434300038a10200000c21000009a10400012d31200037e33200038310300012b3500001e262000003c63400076ff23000687330000084104000502a310003743210000293130000d5a02000868b3100008932300037125100045920500036334300036233400035e3430002902130002451000004a1b03000102352000284b0200027c251000223b030003513430000631040004ce3310000053010002e4b230002e1b420000003140002dcb340003463130002dc1010000f532300005210400034332400033c3240002357320001e210100071a34000033f10300016133000003b2100000f72410001ec25000003c1020000292120002df35000072735100032d3430005c82150000da35100032335400006310200009a6420000112000007f72050003a7b4100076f61300026b1000003173430002612240000cc31200020321000070535200030d34300030c3430003102510000c03300000ce3130003033540001313120002243510002350000000b835100030025200016a6100000b43300003f533100010f2310000a93520002f53320006e1a030000a63210001a61000002f333100076f10300006c2100001a010000076ff300001483210002ee35400013523100051d6420001a0e030000526400003932100002dd3240005027300002e41030007d62230002da3540002df2510002bfb30000502a410006dd35300007f3120005a735000007e35100013e2210002d73540000992310002d33240005752250007c82240004553500002cb3540002c63240008041030002be2310004f66410007bc2240007a620500009aa310000d57240002bb3410000963400002ba32400050ba2100005e350000245b130002b73430000f53500002b63230000593120001e20000002b92510002b13430001db0000008661000000cb7430002a3b020006906030000493510004be7300004ca64000048f3230000d833000071b35000027422400016620400011422500029134300073010100009f2500007c610300022232000076f10100028235400028033200027d34300027b35400027725200027331400026bb4000076ff200000847430005d22320000137400001a30000000e320200001334000077322400026434300013c25000000b35000000a35000025d34300019800000025a35400009c34200052c3400000e963000000035000018c00000025032100024f3410001a0f3100079c1020002e1b410000637430000cd20200064b3520004df21500064035200024510300023834500065a35000011b3500002353320002343240002333540002303540007aa30400022c3430001db6030006e110000047d64300023510300022934200003c7210001a0e2300026931300081db100002203310008af23000079b34000021c3130000ac2150004be6130002133140004caa4100079e32400068c35000020d3430001a3b230000ae3400001a1b1300079931300002c2210000f13510002013410007152240001ff3140000f1341000198b230003a77310001fa32400009ab420001f63430001f534300018cb420002a31020000dd3510001eb341000284b420007eea4200013d0000002a3a010001e53540001e334300005530300050210000043f6400001dd3540004beb320001da3540001d93420001d33310000c835100047233100016ab230001cb33400018725100031b1010001240000006e42240001be3540001ba3240002661010001b73430006d52340001b13350003d73400006d42030001ae3430004be1000000d57040001ac3410001aa34300007d3500001a610300011134000019d3240001a11030001a010200007d33000033f7310001a050000013db2300065134000019334300019134200019034300018f3430004003310000e900000018833100001c35000023510200018c1020001a04030001833310006e41040001823430001813130000cb74100017d3540000813200002a3a0200007830400017b3320001783430001713130000cb00000016a1030006901000001653420001643430001623240005867230005373520001cd23100002435000009a0000007ba35000058660300014f331000024330000266a010002992040002e172100014a3420001247310001463430001e2a200000840000002a3b0300014235400014035300014920500013f3430003ac35000013734200013334300069e1000004ff3530001a04000000527410004f43510000cbb3200006300000012a354000128342000235a020001223430001213430000520000002af34100012034300000032000001b21500011934300005f2130000f522400067a3040004d8353000266b0300010b32400003c0000001a6a020008983300001043410001a0a0100069e6340001013140006693400002fd3500006311020000fc34100016a72000056b1000000f33140000cb7200008333400002a53230008ae3030005c72030000f12520003b73500000200000000ea3420007fd25000057f2020002693410000130000000e134300050262400027430300023b2030000d7332000383623
  | 6 => 0x29c1000000491000002b610400000af3100031e63400006234300006132300017c30200020333000031b10000014330500006034300005f3430000621040002e825100005b341000198b430002aa60300005a34200005c10300010f21000005c1010000593430002ce3300000583320002aa10500009e102000057321000019b1300005431300005233200005135400004f34100016830200004e31500004c3240000541010002d710200004a34300004934300009510300041c2060001adb2000000ae23000047313000046354000045312000043313000042343000068b020000413320000491040001392040000df30400004033200019674000003e3430001313120003a52400002af3040001eb2150004132030000d42600002032120003321000002b5e320000abb5200007db5000028320600003b3540002af35000003a34300000bb120000c634000028a251000171b4300004c25000003732100012a30300000ab420002e83250000363430001afb2100003810400008210200026f10300022b3610000bfa2300003533200022a3620000351040000351030001973600002921020000313310000303320002ac70300007d1020003c620600001026000018d20500002e35400005d3010002d136200002c36500003110300013e65200002a321000226e32000029354000190a510000283240000273120002b510200002633200017d20500002534100029c2020000413300000e97210000197140000233420002f925000023625000002235400020120400007e3610001443600000be30400021f3620002ac1030002d53020000ae3600001cbb5100024e360000068b5000025b1050000da36000007410100001e32400017da0500001d3430001cbb0100000630100027f36000029be4100001b33400001a3420002d910000012e3010001273420000ed62300001834200021236200001734300006f10200001534200001334200024c22400025b100000145b3100001232400001426100024b34100001034300013db320003ac60300017b2240001353600001b921500000e31400000d3240002cc1010002c76450000ed73000029c10200029e25200002936000029b10100006210300026f10400000934300000833200000533100008b20300022560500024034000015b20200000a1020000317050000081040001c2210000008103000364754000003323000002343000360360000270a230000013310000021050000003540000021040002532040000b936000000110300035e20300029b50300014ef130000541030003b1100000422b410001ada500002d7b200002b574000000a40300030520500010c341000160a4200004910300008d3610001901000002b07500002aa6340000a7732000116f2100032175000000b7100000863600002d010500000f30100003d20300026c203000368310000116a2100020e305000321350000059360000350f300000d9360000112a300001e236100020071300011bb3200022610400015734000014c2130001d4750000150b3200022510300022410500022310500003810300035b330000150a10000032b32000434323000160b210000351020000db31300029cb130002c1352000226e42000248105000190b210000d53400001ddb520001d83620002261000000d731300024aa1200003110100022410000022310000029c64500012b25000029b6230001973400000f563000021d10400015d1000000ab60400029563400008023100020e3400002bb25000029cb530003d32050000ef652000196b3000029be420002aa1020002481000002101030001e13500004177210000757150000f510100011640100008e3400001bf36200023626000021734000038eb5000006b205000340b5000017fb0300011650400014ef0200013e1000001752210000803310001b8362000200104000116f3200028033000000af400001392050002b510000006b20400005d34100000ab400000e03600001573300000dd3020002b01000000757340001f41010000efa400003793600001703040001cf3040001cd3030001ad3510001853120003793400000f620300007d7300001892500000c63600002251040001ab3610001a936100029be200002921050002481020001e13600000122120000081020001afb5100004ba2100019f7040001961000000ba3400001512430000021030002e5e10000019b5100000110100029ca530000b020400031434000026f62300022620200017d6210000ed740000210a51000038a1300044a340000001b400000027130000bf10000021d10100004e3050000deb320002707500003f41010001dc1040001cc3030000d93400002b5500000422a010003f33420001d43500000ae3400000e72400000562310001cf3600001cd360000226e1200031cf400003a82050001da1040000cba300003623600002101040003623400002e12120000381000001d410400006873000031cf200003426050001d21050002d310000017d7030001d0104000116f310000ab62100025f6150002001000002c960300041d1000001cb1030000337130002001050000336100001c510100012821600018136200005633100025b10200022b2400001d21000003421000001532040002261020001ad61400024a63400026f1050001b82600001cbb210000bfb430002486340001be104000340b4000003110000032421400036473200000af4100017fb530002acb500003a710000021cb020000a763000033e31000014ef410000a761000007f20400003e3120000351010003e83050001663610002265040000503400001dca5100044a33000030f1000001bd3300001b51040001ae10000009735200004971300015f35000036b75000021d10200016d2030001af1030001ae1030001f13030002d07520001ad1040001dc103000002a0300024e20300014020200009e1010000d72240002701000001a61030000dbb4300029bf4000007031300003872300000b724000082710000190b3000029be100001d410500000b62000024e3400001473610000702130000483310002001030001293500002471010001cb10400011d20200009eb320001d2a230000d72120002266340001c51020001fe22000013d3510002b5e300001607230001981010001f4103000223645000095b130002d761000008e360000196105000075710000141303000226e130002aa7250001901040003b53310001be10100018e1020000321010001353610003f21000001b32600001967230001506200003aa30200017a36000018810300018b2240001871030003582040002e123100028f3300001961010000756300003ab34300021d63400031ce20000082b32000116f43000123a010000703300000923210000aba2100009a2200001b510200006ca3000034160400017d1020001a6a51000350e300000d53600001761040000efa300001af1040001ae1040001711050001c23040001dc1000001cbb2000019a24200000af100001ad1010002e5e400001b5b21000116e0100008b2400001da7030002fa35000019a3210001afb410001e83620001b5a5100012036300002836000015c36200005d3610000edb300002fa3300001a61040002eb3400001cf30300000a7200003973430002251050000483120001afa51000160b520003943230000ae35000025b6250001afa4100007735100038f3040001173620001601010003903420001cb10100015d1040003242040001ad63000038b343000074b010001d473000041c2050001f46410000e13600002fab4000038e1020002ac7500003833420001551030001293600000efb50000303b0100021d1050001443400001981050000b02050001ad61000006fb3200041c20400019610200021da4000014e103000350e100000ef61200000271400022b23000000160200004b6500003e926000010836300014b10400019010500007da510002ac6030001de31300018e10300003b3300000432600001dcb310001461030001cbb5000018810400014ee3200018710400000ae300001053630003f2b0400013e10100013d104000353260000062b430001422030000ed1000001023610000bd22100020010200029275000017d1040000fe3610001ad102000032b310000b822600017160500019a22100001fb03000225a050001dc1020001761020001dcb4100017fb430001711010001c221400014510200038eb300001ad23000000a4020003693540001f4105000054b1300017fa530000c73010000326300004061000001a61000001a92400001d2645000223a2300017fa43000363304000049b430003507200001cb62300001fa0300001961000029c6020000532030000a7a5100011322100034a730000032b410002d97310002e73400001cbb400001c56510000253100001601040003f110000012a3400001ff2050000efa500001251030003ef30100007f2050000e03620000dba030002e57400001231050001551040000a71010002b5f020001afa0100001f6520002972060002743500001d0b300000b536000021633000029020300030fb20000035b320001dc1050003aca0300016521200014e10100006fb5100000a4040001df3600001a03600001f410000019010100026b205000066221000160b400001f4b500001237210003492400000ca21000014b101000031b310003df61200011610200022b260000349332000150b520001b56340001121030001d010000007d10000014610400009624300037d340000116e410001d410100017f1020001afb010001ae6230001d433000003c20600014e404000151202000150a520001ad6340001dca4100024871500013e10400009f30100009e1000001f47400001a6b4100017d1010002477150001cd340000116e200001101010001cb105000428b0200000af420001e0205000075714000303b420000053300000386240002e5e2000027e2060001323200001a6b3100014ee1200032b3420002b734000021136000013a3040001783120000efb3000004520200000b71400010410400007561500004bb2100016010300000810100023030500037f31000040a65000026730200018c2040000681000001966450000843600001251040001b51050000327100001987200001231020000f92020001906340000f51050001501010001ae1050000e034000014e1020001102310001ad105000008b320000812040000ef10100036630200032110300010e241000008100000321102000002b430000ed1050001b325000024870300017d1000001603500000e9105000001b310000af3210000196130001a610500011610300022575400015a36000013433000015936000006cb500000caa100001472400001dc6240001693150001ec36000017d63200021ca0200011210400014e50300023536100024760500014671000019f10500013e10200017f7500000ab352000150720000340b3000007db020002f27300002d3b42000341100000098340000067232000110104000437a300001164040001a6a310000e232100021d7510001613300003a526000000b63200019810200000a5020000db10500030133200030035400030310200001b22400030310100014ef030002fe3420002c9b410001606200003673020000da350000321b020001e22600001ada400000432030002f834300019010200000aa41000092362000116e3000015031200012e25200009136200005631200016075000000af430001041010000b63300003f62030000b73040001556230002e5e3000018810500018710500008e3620000db1000002f13430000496020001ba3600000cb103000104a230000ca1030002b5e020002d77300001506340002ef3430000853630000ab605000032a510000a3202000200725000068b0100003f22500017d10500017a34000017610500021da3000014e1000000f51020001ad65000017110200008022100016d24000000ba3200014b100000038b0300009d2500002552030000ef10400014ef420001f475200014662300007e36300002b30400019672000011610000007c3620000ed1010000387400000c63300001d2a020000e910200013e6310003d52030002266020002d93310004053500000ab60300002c201000095b400001601050002d91040001101000002d91030000bf1020000b933000017d20400011650200038eb4000013634000017f100000176604000321b5000007da320001183620002d31020001551050002d23430002d13410002252050001f434000025f7430002cf3140001193400001dd6200002cd3140000242050000703610001f035000017da040001dc75300014e1040002ea7100000a7b320002eb36000014b1050000ab1040002cb1020000c2240000187a0100014a2030000dbb130001ad2500003d52600002c63130000a710400000a50000017fa030001ab2600001a926000000a1000001461050001236450001d471500007db320002cd30400010d3600000dba1300016010000034720300009e10400029bf300000db2020000cb10400024e2130000ca10400013e10500013d1050002b83410001dca210001cb75400009f34100011b6450000f51000000cba120004233030002b43240001323600000951020002b333100005f3500000893600000ef10200026c20400005a36100013eb300000643300001907500002921000001d0b500002eaa400001903500002a8343000055361000116f40000110631000225a040002a533200003f2210002a2343000038720000417a010000403610001251050000fe3150001b575200010332300004bb5100007d1040000db1020001ae7540001cba200001ad7510000ab10000014ba2300029d3430001e520300013eb500002993420001041000002983120001a67540000ab1020001161040001a67120003153400000a710500014e6030002913310002972050001121050003d524000019f754000146b2100028f31300014b6040000751020000f564500003870300007410200009d26000010a360000116e210000ef6310000e52040001101050002d91010000dd2050000e964500028834300025fb210001d4b5000009510400006c10300015e2260002d3101000068104000321a3200028434300031ce100000f57150001a335000019072500020070300004961200001935100028033200007da02000160a400001041050000337100000173610001dcb5100001636100001fb530002d972100021db5000006210200027e2050002aa6040001466130001472600000db64500038e10000005c10200040c21000042c7100002c335000017d75400027734300028d320000002a0400007d1050001767520000f510300017172100027710400005410400020060500007410000013eb4000024536000005d3020000ef10500004b1030000ab1010000491020000bc2030000a710000000af23000112a120000ca6230000ec20300000ae210001adb5000000f20100043db400001733300000497140001607540000751050000741040000386130000c131200003e3420001adb300003a035000012e2120000381050002623120000bf615000261343000155754000033b5100003510500025f3430001c336000000b61500006c10400043a72000000ae2000003310300006810500025f1010001c334000025f10400014e74100035a3310000321020003217300002486040000311040003f1b0300000b72000007510100017110000001961400014b7510000381010002d010000025634200010320300022c3600000ed7100003f17400003582030000e910000008032100003273200025f10000004a21200024d35400034726000014675400024b3420001f470300036d230000068a520000cb1050000dba530000ca10500013d7510000053100001a6b5100002834000029ca0200010460400024231400005c10400007d1010001c57430001dca3100001f1040000ab63400023f3540001413400002fab300000bb2030000612030000a762400000af2000005410200001910400042c73000004b1040000756100000491010000803230001cba500000142020003eb3300002aa1000001ff20400007510000004bb410001cb7500002373320003426120000063610002363430001f47500001761000000c436000000630200000bb520003f52600001231000001257540001b5b0100025032300014ee040001da60500009035000004ba4100020060400003810200022510000000b10400006c1000000702400000f561000000a10300000810500014ee130004123400000cd3300000021020000331040001b51000003a13300001f321200021c7300000011020001743040001dcb210002771030000321050000bf70400003110500007db5200000ae310000ab1050001167430000b42030001607030000a7103000039200000190b4000022510200008275100022520400019f732000112754000406b210001a530300007d6340000021000000383030001e02040000356400003f17100001af7500002d521200011075400007db420001ada3000016e2030000d630200001f10100042c7200000e22250000951050003ca34000021b34100021a34300041061000015db2100017532100021832400004b1000001a6a4100000c30200009731200021c10300021532300001910100007564200001fb1300004f3400002d63100003ed36300025f10300008934000001fa5300042c10500020c3140001047510000673130002ba36000004433200020932100029bf1000001fa1300020734200019b2600002063130001f472100022471200008210500014e50200006c62300020334300001d3200002023130003f17030000686340002013410001c5b2500042c7130001c510000000b1030004053600001767310001fc34300017174300000a1040000f57320000331000000546040001f534300014510000003210000041d1040000dbb530001cb35000003b2100000011040000832020001e1340000116e320000422030001d4b300001ee34300026426000009030400030f6510001172060000a7b5100022560300005c6320000503130001eb34300007da4200006275100000b2120000751030000253400000821010001b5b230000086410000032010000382130000072120001e6341000198100000318a4100001f10200014b7230003ea31400002b22000001430200014e50100000b61000013ea5000003c3030003cd36200041b25000000ae410004412030001df34300001910000006c10500002b3600002e5f2000002330100002936100002230100016636000031cf100001dd1030001db3230001cba300001d93230000d42400000db71200039433000015da510000386450001d8314000035a0100036bb010002b33400001457310001022060000f13100001cf31400003564500013d7320003ff3420000e62400000cb7540000ca754000223a0200000b1000001cc31400002b334000226a0200002730100005c10500000a1010000326420001165000001c63420003ea3610001c53430001682050003ba362000196b240000eb2100001c51050001c510400011f3020001c43430000541050001c13310003f733000014ee420001c326100016060300004b1050001bf31300004910500000b3120002d7a20000350f1000000a50300000e3620001bc3430001b82400000073120001bb3410001702040001ad71400017d2030001b83310000362500001b734100041235000002835000014ee020000143120000621010003a536200014ef3200014500000001f1000000196340003973500001b334300007d7500000112100000173100001b134200017d6050003c33140001b03120001237130001b51030001b510100041820300039260300007d35000017da030002c96520001af1020001127120000ca61000011b7320001165030000331050001a83240000ab7040002ac62300003210300003110200031ea100003603400000db602000106205000292b210002683600000ab7520001f46030001a43420003b73040000a77350001a134100000b62400003c20500019f33200000931200015db5300000a62300019e31200000864500019f10300040a61000019d34100000b10100038c36200019b3430000026520001047230000d82060000b33500001cba4000000420100019934200000ae420003822050002e5501000198b5000012e20400019072100001f10500009575400023a30300007521400002b20400006875000021b3400001230000000683500000722150004441000001943320000191050001961040001961030000702600002e550400035325000011b00000018f3430000497500003211000002e5f3200009f35100003f321000116e400000dbb03000146b4200018a3540001de2100003ca36000025b71300018932400011600000018634200001fa430001833420001823410000827540001120000001803540003f130300017e35400022562100017c35400017b33400017934200000b105000032b21000176331000174314000116f200001723240000f531400036c36400017610300000634100036a35100041636200002c2400000f03150000503600003bc10200016d33100016c32400016b31400036470400013d60400016a3410000011050001a33600000e97310001693420001683540001663240000ab20500014e5000001643410001c134000017d6040001633540001133210003c33100003b433200004821200000420300015f34300010400000007573500037a3300000747540002c336000015b33400015a34300015834200015d10300036ba21000296a410003aa352000123b2400015734300032f61200015632300005cb21000226f020000732100001543210001533420000de73200037d35000015235400020e3300000cb71200015510100006c75400011bb1400038636100014f354000019a5100009eb510003ab36000000210100015010300014c32300014032100014a32300001f60400016c31400004bb31000148343000422b010001e63600000ed000000350e210000e900000036bb210003673250003ba36000017a3300003f536100014533100014432300014334200014233100014131300033d363000110b43000116b310000027510001451040001451030000f333000013c314000112b4000005c75400016d26000019f102000225a210000b7204000139354000138343000190b500001373430000547520001142600000e22210001353320000de0000000702300000bf74300013331400000b61400037f3410001c133000004b7540000a771400004975100002021500037410300012e34300019735000012d33200012b34200015e22100012a3410001293430001283540002113400001273430003673620000dd20600012632400040a105000277b4300021b35000036b10300036a1040000cb0000000ca0000003a620300000a7400000f5b240003433030001233130001223430003ac20300000a3400001203240000d535000012310400001fb430001231010000edb1400003375400011b3320000e9b2400003273500011934100011834100003172500017610100005a36000011b1040002f835000011b1030000ad30500029ba100001153540000bf00000021132300000110000011434300005032300030633000031ce210003a230300027710000005410000011135400031430300009e7320003263060001ec34000034926000003d24000017036000035410400010f34300010c3420000b330400010a3540000a771000010931400034336000009571300010834200015d1010000bc20400001f7510001afa210001963300002c33400000197510002e5f430000efb400001832500002f936200010534200034110400036ba510002d7612000346213000019710000032a410000827320000cab42000033a510000fe3420000fd3410000f57100000fc3540000fb33100036b10400009e00000000b7530001451010000f732300032d2030000f63320000f43430000cbb400000f23320002d9b0400000af210000f13540000de74000034436000000d21000016a3400000ee3540002777500002e5f120000017540002bd2600000eb3240000e9331000116f010001cba210000ed1040000e73230000ed1030000e91040000e91030000e63320001ada200002f83600000e53240000e43540000e33210000e1343000417b0100007da5200001d21200021c651000224a5200002b2240001793510001ba30400030310000006f7320000de3320000dd36500031b10100013db510000de1040000687210000de1030000da3510000c62300001f462300006b20600040ab400000db1040002a43400000d73340001231030000abb230000932030000d63120000af2210000d82050000d432300000ba520000d23430000d133100034110500031ce310000d03320001e634000035a3040000cf34300011b10200037d3600000ce33100019072300035a3500000627430000cd3540000cc33100016b3040000bf70300007500000005c7100000740000000ca1020000c53410000c431400000ae43000068a5100004e3400000c33430002fa1040000ab7050000547130001606230000c13540000c034300006f0000000316040000bf3430001ea3320003043420000be31400004bb010000497430002fab500000272300000bf1010000bf1040000bc34300005c1000001c33230000bb331000145a210001907300000ba3130000482310000bc3120000b83540001903300003bc1000002ea1040003a03600000b63320000620000001dd6510000b53420002fa75000007db530002e51020002c13240000b43320002fa73000009b2400000b235400001c3010000357320002e022400008336000031b1050001da65200000b7150000317310003421020000ae3420000540000001cba310002256040000502230001643600001456050000ac3320001d06520000aa3540000113100000a8332000029301000056212000226e0200029be210000ab1030002e5f1000033210200000a5010000a43430001ff20600000ae40000075b540000a23420001966130001c6341000074b430000a13430002fa1000000e62030000e910100009f34200021730300009e33200032f1020001967300002d010100003261000015a21200013330400009d34300009c34300009e1030000da33000009b33200009a3140000c430400009834100006fb540001df35000009735300028733100001fb2300034724000016a350000095313000215213000038000000200603000094324000068b5300000af300001ad6120002ba36200009332300003e2040000951010002aa6050002c710500004324000003500000028436100009031400000b6120000de10200008d32400008c34300008a3320000320000000aba0500044b3040002c2213000031000000032b51000002a510002b61030000853240000843430000823320004472030000813510000a63300000dba020000832610001e020600005cb430002ea10100008210300000a5040000b33600003ee20500005a35000020334000031e1010003202510002e510300007f35400007e35400000873200007c3510002aa1040002e5f400002b5e1200031230500007d10300013534000027533100000274300007b3320002ee36000006f74000001f0000002463120000017310000951000003401000000342030000ed330000075a1400022c22100000b61300003c2040000773430002e54040001cbb3000030d10200007634100008d3140003327500000bf1030001993410001e6350000038b240000733540002d01020001a6a3200039d3600000741030002583500000663210001113600001cba410002cc10200029c10500036936000006f3320001db21300006e31300000b0000002e5f3000006b35400000a4000002bb26000006a3240000e72030000e9a01000032b5400006f10400000a00000006f1030000673320000080000003b033000006531300029210100017d60300006726100006626000000200000015131400006435400017da2100019fb3200006334100000100000034110200029be3100017f652
  | 7 => 0x3260400002a602000026504000001b25000035100000003b5000001ba6000002875000000a102000018a52000012f4000000d721000013f30000009702000013a30000031f40000025a2100002310500001d760000026f32000005102000004312000008b21000004103000004101000018b2100001e362000023f1200002510600000910200002410600002310000000ee20000008103000005403000026634000022105000000b52000023f5200001db21000026e5300000333200002510000002110400000ba32000002710000022330000001b6000001010000000310100000310300001af54000002332000028f0300001ae51000002104000015100000010603000002103000001343000007102000006713000020105000001105000001104000028100000005e5400000c72500001f10100001d30300000fa50000005f3100002770400001b361000006103000026e30000022a6100001af2300000960300001ae20000023e32000007b60000023e52000019e5000001b612000000100000028500000000331000000b5000001d36000003420400000010200000010300002ef5000001e105000021105000003a3000001d10500002ef3000003060600001c105000013f4000002010000002960400000970400000410200002010600000ba3000001ab2100000371200001c721000012f2100003010000001b615000025645000006614000024645000027b60000033100000031f02000017f51000023505000017e5200000310200002d10000000210200001b10500000110300001a10300001d603000023f43000026f5000001b713000005f40000006715000005e5200001d10600001af4100001ae3000001b61300000271200000271300000072100002364500001cb21000028e4000001af3100002a61000001ca61000023e14000036100000022b21000019103000008100000005a21000026e20000000101000003613000004a31000014f43000003a6000002264500002ee30000013f5400001aa51000012f5400001bb3000000770200000ba40000013e51000012e51000031e4000000fa4000002163400000b66000001b101000016b3100000670400001a104000011702000001100000002b20000018b62000013e20000018101000014f1200000b621000000b40000006604000014e10000005f5300001b64000000371400001a40500002bb30000012f2300001ae3100001d74000001f65100002776000003660400000c70400003373000003570300002210600001b61000001f60300000540000001710400001ba2000001ae40000021106000019104000017f1200001610400001620200001510200000a602000002714000002100000011602000017f03000017f4200001e64500001a10000001b240000032a5000001f10600001d64500001c645000005401000031730000017e0300000ba5000000da60000000a60000008b5000001a50300001810500000fa6000000ee21000023e0300000d10000000ef54000016a6100001cb4000002db3000001710100001f100000005402000004602000014102000018b5000000bb3200001fb60000005e5300001310300001210300002ef1000001e10600001c100000016105000017e32000013e5000000261300001ab4100001d340000014e2000001740500001c10600001b645000017e4200002572600001510500001f750000013f41000024726000012f41000016a0200001110000002562100001a62300000c70500000ef2300001ab3100001ae42000013f31000012f31000033b4000001af5000000540400000fb4000000170500000c606000009703000005f4200001010600001124000000565000001b10600000f10200001a10500002070300001410300001836000000870300000760400001310400001210400000bb60000034a03000031e02000017504000024606000002b10000026f2000000b22100001440400001aa31000013e21000004612000011105000013405000012405000013e31000012e3100000c703000022762000035303000006621000002610000001a60000017f0400002fa40000006714000018620000004b12000014e3000001ba50000031e50000021765000019105000003b2000001876000002070400000e103000002a4000002a740000003a40000008a60000020726000016b51000000a5000001710000001010100001b660000006603000006a2100001410000001e60300000f10500001f762000003b32000016634000012e01000018704000022b30000015642000016b41000002b32000033360000001b43000014502000018106000013503000012503000000330000030b62000028f0200001f35000001070400002ee2000000160400001710500000420200000db21000005b2100001e76200001b26000000371300000d105000004b31000028e0300001610600001d72600000e10400001af5100001c76200001810000000bb62000026f4000001d623000015106000027703000017e0200000ea01000014612000035b5000002f100000000b31000016a2100001262300003460400000e405000016a41000014e31000015b40000014f4000001cb60000003a51000012e42000011640000003710000001603000004b01000002b6000000bb31000019f5000000ab6000001b761000031f5000001a754000014104000015b60000030605000000a3000001af20000013105000012105000013f1000000d106000017604000031f01000016b30000002a3000000c101000010656000013e3000000f64200001110600000e503000031e3000001db6000001ae4100000b10400002ab5000001070600001a401000007360000026e10000018a5000000bb30000017f52000017f5300000ef21000022b6000001660400001af5200000120500000261600002060600001ae43000015b5000000760200000f10600000e623000012a0100000a104000005e21000005f5400001bb6000000ee42000000b1000000ba6100001876500000c106000016b0100001bb4000000fa21000036603000026e40000009b6000002736000000660600000b10500000910400001775100000810100002560500000c10000000760500002fa6000000bb52000025603000005f23000006703000008721000005e2000002962100000ba62000027b6200001676500003374000000e10500000ba5200001ab51000005b5100001576500001a500000013f51000012f51000013f52000004b61000017e12000028e5000000d61500000710500000a105000017402000029a2100001660200000770300002db6000002ef4000001f76000000aa60000006b6100001c703000017e0500001e60600000760300002060500000610500000b10000001a504000017e14000009105000017f02000008106000014743000014f1000001375400001275400000261400002a70300001176500001ba4000000f60300001aa41000005103000023e02000031f30000010703000029606000013e41000012e4100000410400000710000000c651000017f1300001ae5000000b30200000bb51000017e53000005e3000000d704000013401000012401000024603000017e1300002274000002410000000162100000b634000023500000002b30000023f02000014f4100001af3000000610200000bb41000003b61000012f52000016b6100001072100002b73000001cb0300000ef51000003104000014e3200000f765000002a10000013e43000012e4300001db4000000210500000db6000000ba60000001101000000b21000000310000018743000002715000028e0200000ef2000000a63400001670200001750100000860400000bb4000002aa5000000b106000005104000017732000004105000005b41000004a60000013f4200000ba21000004b51000016721000005a5100000540500000e75400000ba41000005a41000013e5200000ba42000004a61000013e42000014500000004a5100000960400000865100000ee0300000010400001f360000003105000005e40000034a04000031e0100000a10600001e100000006301000016a5100000210600002071300001ca4000000110200001bb20000031f3100000e50000001c303000007645000002b5000000aa4000002f64000002f60300000510000001270100001450300000ef52000013504000009106000012504000024605000002615000013721000005503000000b6000000ee4300000d72600001870300000661500002a340000000b3000001f70300000610000002710000001173200000010500000c205000015a40000023a02000005f21000003610000004a0100000710600000f621000014e4000002ee50000005301000001703000023f03000016b5300001fb6200001db5000001300000001200000002bb60000015b5400000ee01000022b5000002ef3100000ef4100001fb50000005623000027705000014f20000028f5000000463400000ee5100002276000000610600000160100002234000001074300000c60400000ee41000035b60000010305000005e42000005f5000000bb4200002210000001c760000031e32000034603000033b60000031f54000012e50000029605000017500000031e51000023e0500000d703000002a20000014e12000026e5000000c72600003333000001d72100001eb62000003614000012e23000036606000034100000004a3000000e701000015a3000002570600000264500000b765000005105000001651000014b31000007a60000004106000012b42000004b3000000ab4000002ab4100000e504000016321000023712000004a5000002560600001350100002a603000012501000011b54000005a31000013b40000013e32000004a41000020604000023f04000002a5000000310600000c603000016a5000001ba3000002ee3200000660500000a76500000d70500002272100001bb61000002101000016a01000033b5000002ee5100002aa6000000110600000062400002460400000e000000010b1500001c36000003210000002b72100001e60500000ef01000004a0200000fb54000009765000026b5000000872600003260300001872300001af4000001332100002ef34000026f3000000d74300001210200000160500001133200001110400001110300000ee2300000010600001f704000017e0400000870400003060400000776000000170400003010500000eb4200000bb6100000bb50000008a50000005f51000009a6000002bb50000026f31000032a6000002a712000012e2000000e400000006762000004604000016b60000010343000001a2100000ee31000016a60000010105000010104000005b31000023e04000034203000012f2000000f104000004b4100002236000000073000000470400001670400001e706000010b0500002960300000c743000003a50000012e4000001862400002e104000028f5400000b721000005754000028e5200001c603000005f2000000476500003060300000860300002ef20000006a6100002ab6000001b71200002d10400002c10500002a61200003460600002a70200000e10200000e10100000c000000015b30000035b0300000ba5100002ef4100000d60400001872100000e40300000376500002aa40000023614000026e3200000a70200000271600002b10000000f100000002612000001762000005f5200002ee10000036605000016b50000005e43000001a05000009732000006706000008743000000a4000000ee5400002a101000014f30000026f3400000410000002d10500000d343000003a2000000ef3100002c10600000cb6500002b105000003a6100000d10400003376000002e63000001bb50000003b6000002db40000020714000012e0300002060300000076500000bb5300000f240000029104000004b60000007732000005f41000010604000000b2000000ee4000001c740000010b21000012f03000016a30000005e51000008000000008b60000005e4100001e604000013e40000005500000028101000023f42000006743000017f0500002710500001a650000028f4200002a71000000ab5300000ca0500000160200002a105000028f1200000c34300002b33000000c10500000c104000004702000005504000026104000029100000006000000005b01000023f05000029105000008b6500000b26000000b103000004712000003b30000034605000026f51000028104000004b50000003b40000002a6000000d103000022730000015330000026f4100002fa5000001b614000026f10000028e32000003732000007b0400001c34000000ef5000001b710000028405000005e50000028e12000023e4300000ee5000001cb5000000500000002ab40000028b4000000273200000a103000018b6000000400000002bb2100001d100000023400000013e1000002db5000000174300003372600000ef03000005f3000000c605000013f50000006b01000023a0300001d70300002ee40000026105000012f50000009332000008343000033340000003000000009103000008105000008104000023f45000005e23000026e21000028f40000015a50000033b30000002000000026e41000001000000022b4000001070500000073100000c103000005b42000035b40000028501000015730000004b5300002560400000733200002bb4000000710400000710300002fb4000000b101000025105000024105000005e31000002b4000001af2100001872400000f640000012f01000006343000014640000003b5100002e65000000610400001db0300000000000000ef40000013f2000001f36200002f240000002b64
  | 8 => 0xf20000000e21000000f54000000e50000000f23000000103000000f40000000f30000000104000000e10000000405000000e30000000503000000f21000000623000000e42000000105000000f50000000f51000000754000000e40000000400000000f52000000e43000000f41000000e51000000e41000000504000000710000000000000000e23000000b42000000500000000e31000000310000000102000000101000000403000000e54000000f31000000100000000e52000000f53000000f10000000401000000402000000e53000000404000000f42000000b10000000501000000502000000505000000f43000000e20
  | _ => 0
def Z_I (s : ℕ) := bar 319 (Sgen 319 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 2 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 2 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 21 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 21 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 110 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 260 0 = true := (@span_join (Z_I 4) 150 0 110 h_4_0 h_4_150)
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
theorem h_5_1200 : span (Z_I 5) 91 1200 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1291 0 = true := (@span_join (Z_I 5) 1200 0 91 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200)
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
theorem h_6_2250 : span (Z_I 6) 16 2250 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2266 0 = true := (@span_join (Z_I 6) 2250 0 16 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250)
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
theorem h_7_1050 : span (Z_I 7) 50 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1100 0 = true := (@span_join (Z_I 7) 1050 0 50 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (1291972265116569344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 319 9 (fun x : Fin 6 → Bool => (1291972265116569344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (8 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1291972265116569344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [13, 14]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1291972265116569344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_128214__k10

theorem PEqualNP.Outside.V_meta_128214__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1291972265116569344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1291972265116569344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_128214__k10.upper, PEqualNP.Outside.V_meta_128214__k10.lower⟩
