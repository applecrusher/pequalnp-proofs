import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_129823__k10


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

def rows_I : List ℕ := [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 45, 45, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 52, 52, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 56, 56, 56, 56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 8, 33, 40, 8, 33, 35, 41, 8, 14, 26, 35, 15, 27, 33, 35, 39, 43, 51, 8, 14, 15, 33, 39, 14, 15, 30, 39, 46, 14, 15, 31, 35, 39, 47, 55, 8, 15, 27, 33, 40, 41, 43, 8, 14, 15, 26, 27, 30, 40, 43, 46, 58, 8, 14, 15, 26, 27, 31, 35, 41, 43, 47, 59, 8, 14, 15, 30, 40, 46, 8, 14, 15, 31, 41, 47, 8, 26, 27, 33, 51, 26, 27, 30, 51, 58, 26, 27, 31, 35, 51, 55, 59, 30, 31, 55, 14, 26, 30, 31, 55, 62, 15, 27, 30, 31, 39, 51, 55, 63, 8, 26, 27, 30, 40, 58, 8, 26, 27, 31, 41, 59, 8, 14, 26, 30, 31, 62, 15, 27, 30, 31, 63, 8, 33, 35, 40, 41, 33, 35, 39, 40, 43, 46, 51, 58, 33, 39, 40, 46, 33, 35, 39, 41, 47, 55, 14, 35, 39, 46, 47, 55, 62, 8, 14, 26, 35, 40, 41, 43, 46, 47, 58, 59, 62, 8, 14, 40, 41, 46, 47, 62, 15, 33, 39, 40, 41, 43, 46, 47, 63, 33, 40, 51, 58, 33, 35, 41, 51, 55, 59, 26, 35, 51, 55, 58, 59, 62, 55, 62, 33, 39, 51, 55, 63, 30, 39, 46, 51, 55, 58, 62, 63, 8, 26, 40, 41, 58, 59, 62, 27, 33, 40, 41, 43, 51, 58, 59, 63, 30, 40, 46, 58, 62, 63, 31, 41, 47, 55, 59, 62, 63]
def xs_I : List ℕ := [0x2fc1bb5135f577ebb750ad0dbf357b6d0f04fb637e573c13fa129bbf2b9fe397f03fe0003e00fc3fe0000007e0000f81f81fe06fe0e7e07ff003fff073f878, 0x3efbf1e5ffefff59e5e5f9dff6af627febaefffffffdaebbbf77d1bffedef9000000003fc07f0000003ffff801fe0000001fff8fff00007ffffc07ff83ff80, 0x36eb0081afae4201c5e5305f74a24077a208ddf7a4202eb91324c0bbfec44807ffc0003fff80003fffc003fffe000ffe001ffff00007ff80000007fffc0000, 0x3bffddffcb0b8c95f9fffef658cb8cffffff8fbdc7b9ffffdffffdd3dce8de6fffffffc00000003ffffffc0000000fffffe000000007fffffffff800000000, 0x3cf3e1e5f3cfef190081c098200c007bcbaeeefbf7fd88221c47012210109007ffffffffffffffc00000000000000ffffffffffffff8000000000000000000, 0x3f7dfef9fdfff7fffef9ff1fbfffff420c30f0c278c630c3e0781e3c631f23b7fffffffffffffffffffffffffffff000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x4
  | 5 => 0x222
  | 6 => 0x672
  | 7 => 0x3ce
  | 8 => 0x35
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xf120c7dced022b1dddae258c26302f59
  | 5 => 0xfe2650f5fd9d89cbfd59247bfc2e5d52fb1ac9eefa50ffa3fa052e51fa000605f98f4af5f8fbbf7bf8e2920df8cff203f7cb6795f6dc8f3ff68d1f2bf66acd89f5d38457f5182cfcf4eb3a4cf4eab23af4b6be92f46baf39f3e27ddef249aae5f1e3c545f1929df4f0152680ef835ee7ef8330dfeeb9a816edf60a0dedaca15fed81a61aecfe9565ecec876eece5370eecdf27edecda69d0eca4e5e6ec8c70d6ec124640eba90bebeaea9506e9943096e9429406e9075a1ee8c26792e87d02ebe87bf4b6e78badd4e75ab784e6f9a3f3e65a84c4e6518601e4262af5e2ef201ce25140f3e216d800e18e7291e0c7da89dfd9bda2df9b76eadf529563df528c35df40f578df392d47deed6af0decdfd78decbb020deac0ea6de85a974ddded1e8dccfb277dc7acb71dc14ece7db73f136db4e69dcdb316991db151e14dae880ddd9522389d8db69e7d8405b8cd8239bd0d7ae13e2d79ccbfcd7092ddbd6f23bd6d6532018d6364a3bd3eeca17d3ab8b49d39601fad35670e0d1a9e4e4d1a0baecd180aff7d1416aeed0ed3719d0ae676dd04767e4cfcda773cfab2413cf6b613fcf499e9dcee0f91acebe3efdceb15bf5ce86c11dce6c2b15ce69a0fcce07991fcd646fc4cd62c6c1cd14c87dcc063bfbcb5be8dfcb18f83fcadba4a1cacbd724ca12715bc9d02622c9bd4be8c9bb8378c9afc3b6c9a5fa29c958d0d8c81984d5c80ccfb2c7b4fa8fc736b434c711c9e5c63e22e3c59d5dc2c4fc4dafc4daaba4c37467f3c32b7d3dc321dc25c2fac2eac2dc0ca4c25e53dec216342ac1bd7dffc1a309ccc0687630bfbfbbe5bfa43893becf3d18bea9196ebe15192cbdf51186bd673ca5bd3bd47cbd2a02b5bd19a236bce74788bc705afdbb0c45deba99b519ba8d6ce9b9b2ad51b8e372e1b86e4c0db7d6f2c7b75b1c99b727d6c4b672b40bb640f759b4d16296b44d2969b40509b5b3fec644b39b5db4b390a655b31cc298b2d62024b2913cd3b1d0ba4fb138d0deb079b5b3afce0feeaf98ef20af817eb7ae882962ae3fb304ae0b1563ae0456ddadc2b400adbe6357aceb3062ac50ef88ac4036dbac18f296abf6225fabe9a571abc92460ab19c9f0ab100063aa0ebe73a9a09e84a8dbec79a82fcce4a7cedc1ba78b3325a66653e9a659acc6a6412428a5f10703a5ed9bcfa52a9797a4de6e2da4830e4da47c8b9da41d63d6a4144f0ca08550569f33b9569e0d4f549dcf7c399d3b24149cfe5f049c764c189c71487f9b0563e69adf058f985529749852abc096d08b9b9671e3d89599c81994f67a4d93f8c1a993c28bb492f1e76e92c6965a9211c9ec91f68ceb9179c24f90eefdbe8fa192088f518c408f29f99f8e6521a38e087c078d7738338d55cca38d0ea4dd8ca7c0a98bf1dffc8bc0813b8b060cf88a1d11b889f9070e89676a2f88fea62f88750188886b2d5187c55e1c87291a4b8707ecda8701c12185ad613485472cbe85307db18384323383690d0982f8a4de8278a423822465377fd2bbca7c7a43e77bd2c9967bc8aec77bbfa0497b69410e7b5724ed7b4075e07b1f45c37ad3226c7a65f7517a65aaef7a206e4f79942a627989d983793c7c7b78f096ac78c190d078889c52782169d777ccc7147736024976bf8f2e7688a35b7618335e757307be750db34b74a08525746998e8731d09c872b43ba6728a3c1671e2c1c57179393d7097506d6fd988a66fa06c8e6f9b53af6f1fce046ea5c55f6dc19f216dbeed916d0e1b4e6b9df4c76b5288576a72e5296a3470956a1e9dd569283168684d015a683fb32a66036a2565fd79f864b06d7363e4bbfb62108c8061bf5f6e61628086605c3ffa600d79225f532a1c5f47a02d5f3763a85ec93d0c5de44a215cb619bc5c9732015c4cc3895c0104855b3d427b5b1b620f5ab57122594cab555871c1ae57e8a4de57a85c2356e1caa3567245855628c6b555d39186555a2df05557985c554bd89a55420f0d54458119542ea0cb53f44250529f8189527197215200eac5509862934fd31fac4f107cd74ec9b0d64ec232304e9de35e4e81b9dd4e4f72804c8786f14c5b10864b8754ef4b5bd0c94aef1e624ad948f54a6097394a39a0944a2f845a49b06f394952b10f48fbbd0348f7b88748c71506473aae254730e49847306dae46a85ac245a9864b44b2d1e144a58014438766b3437a92ba42cc86c042ad19484287381e41f4514241bc294d41995f7b41501a6940ff5262407d26cd406a271c403e480b4012c06a3fbe65e33f52f83e3f1085613e8fb5923e7fb7593dcc2d4b3d38c85f3cc522f63c1f775c3c0e12d03c0474d33bafaf173a65cf123a0a064039d8987739bc1e2b39a06bc13897304d37c7a0dc36c66bdc369bb493368d1efc367a1f4b366093e935f8768e3562f06d352086be349e99b23499a17b347a2631342b15b833b4cc6933acc3433350bfce329d3bfb3295b0313248bccc320c294d31c97da731aed0c63141e29130cf91d3307e0ade306edca130623c2c2fcc165a2fc236002fb063f02f6c9fb12f23f1042ea95b422df18d2b2bd729b32ae1b88f2ad34ac02aaa97ef2a364aa729c4c49828fdae6828c70098282de1e9267b1a732619eb43248c118623fcbbf521d42d5621bd24e120e6e99a20e342ef1ffb78261ff0e7ba1f5da0771edf64b81e4031d61d04a58f1cc2204b1cb17a391c8b12a21b62b2331aca3f0a1a2beeb119a75b0f18e6f96e182c45391814d0d817e4258517df21ec17660b221689a2ec16660bbb162d25ec143094e213c9773b13c302e113c0852d1392acf613494ac712cf927a128d9c1811db301611c3aacb114c7602112995a110da3739103be6e00fefb7e60f0312890ec02cb00df173b30d290df40ce0c0800cc9ced20cc005450c1ac43c0ba106060a9f53f10a8e4ea40a3f87cc0a2ba31809ccb79f0907844408ac15c70865b51d0834347a081658cb07e9720307d3a2fa07a511ec0729b36e06e82866068e730f05cd68b804fcf38304f01010049f0231038c54b2036db9c902fbdcb4026f9a8e0244462f02049a85005ad55f00491c21
  | 6 => 0xffe81b5dffdd706bffb2c263ffa1f033ff951f3eff950646ff56aaaaff40d7eaff045958fee1f5dbfe9ed3a8fe982e7bfe96fab5fe4a6b7dfe2650f5fd6070eefd29ea1bfcf7f597fc8e5fdcfc73ed20fbbc4dc7fb96ac0bfb73e3a2fb550a70fad7950bfab2df0afa60fd75fa527504fa38dc16fa15ac6ffa1327edfa052e51f9e1d270f9d8c094f9d75e0ef9d23a7bf9a605def972c01cf921d059f906f610f8fbbf7bf8f62892f8e10d22f89044e3f86540a2f84eb029f8194c3ef7d4d467f76f1e95f732c695f712e2f6f6e19983f6d5785ef6b67267f6ac5167f6a287daf68d1f2bf64ced04f626eecdf620023ff5a2ffedf52fb337f509f8e6f505c5f1f4bfea7ef4b54ee1f4756431f46f223ff46baf39f4599dbdf44c3da1f3c258dff3aceea2f3566a06f339eb78f32609acf3184b62f2e5f19bf2bd65cbf2816536f21474e1f1fb239af1f8db60f1d853d1f1c627fdf180e664f16d7701f168833bf13d8c5ff0c818f7f0adca0ef070f5a4f0622186f05f7c90f03d9c24efd7ab37ef662338ef5b474bef3ba3caef118149eef2d8c7eecbefefeecb1358eeae8aa3ee5ea858ee462c9aee1d075eedaca15fed93fbc3ed0adef3ecfe9565ecdf27edecca9638ecc66a96ec9949b0ec4fd300ec4f448eec0af1e5ebdcb981ebd8b092eb8eefd1eb66b69eeb634108eb2f3016eb0c32d9eaf5cb9beab60414ea7bd894ea6e12afea675397ea644922ea3d85b4ea190cbbe9c454d0e9915810e9559e11e950dae0e94984e0e9429406e9240c06e923efe7e8d56a4ae8d48e35e8bc50e9e85a5001e80b1bc9e808d38fe7c1bb9ee7bde493e793d136e77d6f30e75e936ee72324dae6d52b88e6bb6c80e6739869e6518601e5eea03fe5ba9ca8e580ceb8e5252df8e5217978e502d0f6e4d48d2ee4960ed9e466b7a7e440451be432b6ece3ebeaebe3e9f925e3e7b0ebe3e46c45e3c414bfe3c01d73e3a3f3f2e371ac95e35c4c8ce355cc0ae33bb6d7e322545ce318217ae312db5fe30af6b2e2a941dfe29b382fe24542dfe1a9c106e17d4a9be10056d4e0a98f04e07e0adee05f3bbee024ee9ce0115877dfed9210df98742ddf82d14edf5bdaa9df529563df51be6fdf28b664dee56279dee064ccded2a94edecec338deb91112de881f3bde858394de74eb24de1df718dded41f1dde94f1bddded1e8dd5ca9ebdce523b7dcc47335dcc12d96dc95b6cddc7b8d07dc7acb71dc5ce83adc531eaddbd34088dbca94d7db73f136db5e188fdb37086bdb310fd9db12b69edacbc060dac43fd5daa60708da7926adda31aed8d9d50bf6d9d40ceed999ae79d9752d9ad965c439d9638376d9420dc9d92e9fe3d91c8f00d8e9879dd8e3a3c4d8cfe5cdd8c40113d89ccccfd87caff7d8553b0ed82c1f44d8239bd0d7f8d321d7dc2b86d7d70167d7d17daed7cb04fbd7c1d3dbd7bfbfbdd7aec0c2d7a97233d79bf244d76e4c73d7580d85d70d418bd708ac47d6de6362d6d5cce7d684e464d672547ed645a9f3d6218c77d603679fd5fd8a3fd5eb627fd5d75d50d5bce446d5b5225ed5b2ea4ad5a84eadd59f60e2d58c6131d544a195d534fa7fd531f71dd52be8ffd5270ed8d4f82085d4debb67d4daea12d4957bc3d44e2f06d441ea5ed434186ad42b0831d4122cdbd3fd371cd3ef40f7d3b1efa7d37e6287d37752c5d35c4370d34a5d64d1dc679bd18e2d87d18596f9d141b171d135904cd1304ce5d126aee8d111b12fd10fc8dbd100d9e9d0ed3719d0d1e92cd0c86ab8d0c6ac76d099b025d074591fcfdb4415cf83dd2ccf6a10d4cefc0e25cefad28ccef97fcccef39bf3cede5840cea957dcce9f3c2ece6a6292ce5b28face2270cdcdeccb41cdec4da1cdc21613cdb96a62cdaf1a6ccda8688ccd904779cd618700cd34b6e8cd0e6a8dcd0da57fccf8f81ecce9daf1cc41b189cc32083fcc063bfbcbbdeea8cbb846dccbaf5911cb9c5960cb82cdfecb7a2285cb1ab0a3cb19bc5cca67deadca5258e4ca42c0d3ca284d6ec9ff344dc9ceee52c99c6046c97c6388c94d4fcdc9260b72c8d7067ec83b0d01c801fad7c7e61c59c7972438c77657a5c76af6e1c7679c10c7604e02c71fc10ac6f39b39c6e1a00bc6d70e26c6d10adbc6b1e5adc68db562c6671a11c64135c7c5ef07bfc59116b6c58ca31fc5847641c566bbe8c53ede10c4fc4dafc4ee506fc4e47015c485ad05c4246cbec41f1512c3840532c3717f2fc334a623c313c740c30fb01cc2fe9e66c2d5f938c2786c81c25e53dec242006ec2353770c21d8089c216342ac1fda520c1523b8ac14b6e74c0f963c8c07fd911c070516dc06286ecc04be064bff584d5bfb8960ebf9dd741bf3603a1bee6feadbee32d94bed1fe95be7fd036be6ec215be4a49eabdf51186bddce1c1bdd1c43cbd95e913bd9372a1bd850583bd501bfebcf1983abc512df6bc087584bb9d5488bb3e9746bb3c2558bb19c6c3bb14e0fdbb0c45debaf8ed67baf6e21fbab8f543ba95c9c9ba908b4cba85068aba711dd4ba4da9feb9fe42ecb9f88c1bb91ef60ab8d07596b8b4d3a7b8a53216b86a6462b856ecd5b8300b52b81085e3b7e2bec3b7db4636b724b4d8b6f6676bb6e3b4d5b6d5d4d0b6d489edb6ca4634b6beb4cab65bd893b64f3b26b640f759b5de7421b5d89edfb5d8588eb5be307db59127c7b51db23bb51321cfb4b685d1b491c6c6b47fda8cb4019ecdb3fec644b3e37be8b3e1a83eb36bf98fb3626bebb3411115b32b86ffb22a5c29b226dfa4b1def3adb1d3b44eb1ad4cb7b1188a3bb0d67a11b0c8ed72b05da22db037753eb025c43aafec791fafcca661af7bbc54af4e28c6af33c291aec4cbd6ae299af7ae16ce33ae093383adfaffa3ad4dfa48ad34ad07ad2decb3ad2af9c9ad065f9aacf8bbdbacf46460ace48b4aac865e5bac47200dac3c7f89ac3a06b0ac10ff5fac009f1dabe850bdab999cbfab8845d0ab70c7cfab4f6001ab19d550aabc5979aaab13edaaa3a932aa95a6d6aa6e1438aa3b5c03aa17b1c2aa0cc158a976d198a952cef7a905e71da8fadc38a8f6caa7a8eb6d39a8e53cf6a8e2bf42a8b4e70ba89ae987a8975937a86b84dca867c542a84c658fa7c72e19a6fd6a2ba6e5e4e0a6d63ddca66eb017a66653e9a64bcfb6a6418788a5fc714ea5ee8226a5d2b67ba5b591b7a5a42f1ba55e20f5a551c98ca55086a8a52a0583a50684b4a4f5c038a4d68681a4830e4da4254c9ea42302aea3e368d5a3ce2b9fa3565d96a34c4041a328373ca31be838a30bdf4ca2db62a7a2c45a62a2a8f447a296568aa202fa95a1dbdbada1c7b3fea1c6b99ca1c065f0a1565de5a13cfe51a0c3401ba0bb0c1ca068ad9fa0536082a0223cfb9ff4a74b9fc323bd9fc18e069f61c1e19f4ddd2d9f2773c89ea4b7759e7f2d009e7533e69e29be599dce4fdc9cfcd5d39cf5dd0f9cef74759cd96ad29cc74c019cac3d399c99e9789c764c189c4bed839c46838b9c195f709c0efda99c0a627b9b7ece619b7504d49b6e79cd9b574e479b5345999af599489ae917369adfd8b89ad9892c9ad45a539ad3df8a9ad3c2429ac5b01c9aa7f9999a8f270f9a80c04f9a4a5bc49a1f2d989a124a2599c13c46999831e2998eaf60993a644c99382f6b992e82d398fd220298dd5e9898b9357198ae8ec79897dd1698552974984f160898173d2b97f6010197f5668997ed97fd97dcf17997b35fed9791d4a3976ee4d4976b8848971c47389702646996cb585a96a7035296086074956cc77c956b56369543729e95376bf795170cc7947956d19457dac1944b1b6593cd838e93cc897293c366ba9381cfb193702fc69355fe9193269166930d88bf93054a0492ff6ca492e9630192bfc3e5928e4396927b5e95920d534f91b1f9489173f11b9150976c9135ecbe9105917790fe4dc290f6a16590efd0e790e969e790aa05bf909dd00a908a6837903d04088ff049c58fd9b0ec8fba1fab8fa82a118f963f468f95c7dd8f7339bd8f4d28f38f3df8648f2ba4f28f22401f8f0d1a318f069bd88f0305dc8ede4a008ec92da08eb1850f8eb17df58ea69ba48e94078b8e5f0e378e1df9958df22c1d8da4cedf8d9376098d8b9eed8d6758a38d5463068ceda1af8cdef3348cdb50898cceae438c5895bb8c52d61e8c37d19a8bdf74b58bd651cc8baf59458b87076d8b78a2298aebf78d8a9ab6bc8a7b69de8a7722578a5b13948a56fd468a4a19a18a3deb938a3a67168a151e7c8a0d746689d35ee989955c8d898de9538965f6c0895ac50e894ab8a08904b7f888ba2de5889e3bc58895d8dd888dbf13870bf373870951998701c12186f962168639f0f086348469860d63be85f5bdb385b23c458587971785472cbe8544d41c853b51a9851c716784f2e78484f0671884c7085484a5990184a56af9849aa70f83f67e6b83dbe23083d4793d83d2ed4083c355348384323383741c7383692bce83645b3582e576f082cedb7982a3e0348259ae7e8220cf7f81c720008190bc2b818a1c2f818a06238122ff8180f5716380b30e3580a88cd380a401aa80357649800ccf207fe731087f9038527f8bd0ac7f6abd3d7f4338917ef44ddd7eca26147ec2a3397eb66ab07e73f9087e3eee607e2942307e2408ec7dee26217de4a1ac7dd2ba0c7dbf2bff7da1889c7d9f3d057d9e2ed07d090c357d0557697cade7ee7c7cf19e7c48bf237c1d754b7c0069187bff3fa77bd2c9967b7cbede7b73c01b7b679ef67b499a997b1f45c37b0f33ac7af3ea2c7a9a1f407a5ee49a7a5e0b7f7a4cc4597a25ba3d7a233bab79d741c079c7107179bf9087799c1f7e798414a27976841c7948650f792b87fd78bdf1ba787929ce78547f7777e0ad0f77cc1210779a145e77532f6b773982c07739121a76cf7ab576b0acab7680a5d8767957ca764bf35976456e78762fda83761bd9a475f7293775ea14a375ced6e275c34ec8758c67d77562f1fe75563d24754ed8cb7525c80a74fbf7bc74bdb1047491b8a4748ea9637483f1377474cf7d74632f9273f849d073ce48c073bc89967378f1ba735d50557311d50c72f4be5d72244bd47215043471f1ec9171d6069371cba036719d058b71810d1f71779725711d441c70f7c66e70962b50707877bc7062ce937037582e70211669700abaf76fba170e6fac17ad6f7c461a6f3b802c6e7bfde06e6477a66e630f246e567b686e1a6ca06d68fd076d66b4cd6d6295a66d5674816d497aef6d45d5ea6d0e1b4e6cfe09376cdb506e6cbf06166caef2db6c97706f6c5917c36c2b67f56c1475f06c1211366c062d156becd0a06b8af5096b755a326b5e65b06b5884556a7f5ab66a7031a76a4355026a2298a46a0841ff69d4a718694099c569332eaf6929652268b83c14688c551f6878aafa686dad92686a22d96837c82b6807231d67be3bde67a37415674046476663a508663a842e66310e98660f713365eede9865ee030865e9370965e71f5b65d01c46659a478865380a2364b71534648d9b59647fb8a86476154d64667397644343b7642a9ac56429e2a16404549363e4bbfb63e07917638e652f638bdb166379e42d6376acfc6366fddf635b2ad963187e9d62f7d2ec628930bf6286a9de627f874b624490c7624304f56236c89562290a25620febf461b51fa7617b6fe06128761560dfcce2607e22f9606d7bac605ee478604550f3603194036003e8465ffddebb5ff03f275fee113e5fc336715f9b69975f558a585f52ff725f34ab755f31ee2c5f144d6a5ef2603c5eebde575ed1fdd05ec834435ec3d5705ec3a5775e7b0af25e5d1f465de44a215db31c4c5d7d41fc5d5dec985d3bbeef5d2f09cc5d213af25caa5c705c9901825c8510435c6e39cd5c58ee4e5c368b705c116e2f5bc37ca35b799ce95ac70d635abf97dc5a958e375a8fb0d75a6983e85a1e87c959fce5be59f35d01599249a0593c7204592f1bd258fd9be458eb076158b2489b589f064e5896a20d588f7f7a5871c1ae584e3e0f584db7575844163f581cfd0457fe46be57d4eff857bc76da57717c35574cb40d57386e445726dfae5726730a571edd6156a5eabf569e53ef566e8e3356608106561970505600375655ff361955d32ea0554bd89a55420f0d5523c4c255012a8054e1f5ff54d3cd9f5493b708547acc0b546d6aad543b009053e12e4653cb5388538df3175366900b534546a953174ba0530aa38552d922a5527e7439525dcef0524cd31b524c3ccf523bdc5052187e25520981a251e92e8d51df14b251c1fe0f51ba179551b20bfc5192951751898991511fc3be5116281a50b2aafb50afb50b50aaab1150a5866650986293507b183a50797c1750727d93502eeed0502e7ff84fd6dd074fcd0c404fbbef334fafa7034faca8744f107cd74f0d94134edc2d854ed4e76b4e7dff154e6b19b84e4f72804e4ad13e4e395bba4e1ca1844e003a494cf92ce14c8463c24c7e86624c7da2484c5859734c3bce004c199b194bf9c2a84bf2749a4bd5dd604bd5d0f94bc9119d4b70f1484b6331734b415cf24a982e874a7d62dc49f39cb049deb9e4497abd264964bf7d4941b957492743cf48f3fb0748bd97ce48ba9ac248b13baa488ba4b7487fcba7483efcb248126bcd47c914f547c6ccbb47b376ed473b685c46f2f46946b44c2f46a85ac2469660ec46849210465c4038465b0af84655e48945a6bc0b44f04a0844df72a444d2593e44bb293a44a7b4974493e4df446d49c443642b884361ed1e42e239f942e09d714287381e424f797842280fab420d6a7c4209bad742026cc941f4d66641f4c9e941c5b29241af0f3441a3da26419237ea417329a2413ddf2b413b2cb0413784dd4134731341185c7941024ada40eb5e7a40cb03104095f360403c040a40323a7d402d4858401b716f4017578a400ba1713fe7bef03f2eb5473ebaa0d53ea35ba53e9bdcd83e1c3f783dfe26933de898333de14a253d840fee3d5206fe3d447d323d3758ae3cf116353cc016093cc014f73cad6d3f3ca31ce33c4189c43c2fa3643b888e033b81ff6a3b67fb683b30fb6f3b266f7b3b1dc2cb3af212ab3acc2e613aa011353a9ea5053a9c1bfb3a7a7a423a6400343a5107013a00a84739cac7b539a548673992061a3976670c3970070e392991293923bd65390812673897304d38647c01383807da3813343a37ceec3437bdad973798b7413779efa7371827013717866c37119248371101de36fbee3e36c8366736bc82c136b5717236a5eb8f36a028e836968a2235bb836b35aab0d335a9f2e13599a5ed35266d8634ca0a0d34b7ead2345aba5f34598fd734545b71345374ef342b15b83422ad143416e536340bf14c33f23c6933df972b33547561334750dd332f896e332886f3330b7df132e5952e32e1029432bfb0e432a8f4cb329d3bfb325d5e2e319886323177f3973176b1e2314d2f9e314631fb311a15b63100046b30f7ecba30a5ecfd306143483047180830279e0030013fa92fd275af2f84b4ba2f516bcf2f4e80112f262e392e1344c62dcda5c62db776a02d77638e2d74e5da2d57f8282d56d0f32d1dab282d1aaa1d2d072fe92c847bcd2c5299bd2bbc14cd2bbaa9022b941df22b7640082b70de332b1972e02ad34ac02ac611e02abc02332a6adf6c2a1cde252a18b46729fbf07529ac8322297edb9829504c25292a34cb291dddea28e4c5ce27f8b6ed27f437c827de66d927dc6e4227d3974627ad05ea279f0ca12799865e27813d1b2747691e273b1adf27340406271020ec26ddba3626db770326cecb4426a7a590268c294c2673397f2658e0342623a30f2618ed5a26153de4261137d82603b79525d471a025876fb525858b2f252760292503ddbb24e7e0aa24e4ab05248cfd1e2463b91624554a55244c33b92424642923d8266f23c04b7923875bbd232da357232aa4b0231a4c8422ddce8122d5935e22d404f422adc13d227806bd2230def721ed533c21d42d5621865fe3216b916a21484506213d559c20e2bb55202847121fe3abae1f6680eb1f57d6b41f22a1571f1b41281f18718b1ef3fccd1ed4bab41e9d30371e9610a91e89a4491e56919c1e4e12771e33b7921e2a587a1e26dde11ddd4d3b1ddcdf6c1d973ba21d4e127e1d4b130e1d3342681cb304811caf91661ca272be1c8206cf1c7fbe951c7cb6b71c62f7d81c4f315e1c350b6c1c23fb3b1c0f27221bfdaee01bf45a361be7d1101be168671ba890fd1af2fc071acf9b4e1ab4feb11a86d0101a6966d81a6542841a52b7cb1a345c581a2beeb11a29f0d91a1fc1c21998647e1992fdcc198966ac1952d3241929f06a1920282618f96618188b4723185d4de21851d4f2181adef81813f649177b8999176e355f17412ca917202ce5170dc2fe16f53f66169f79e7164db22516441fe01641cba81590745a1567cee314f4f5e4149f20e1146afb6f14422b74143a50a913bcef7513917e04135c4d7f135a66f513496423132644df1322b8991321395a12974add126dc60d123931c7120da70f11fbe7f211745db81167b0d4115c0ebd1146ac3f10f503b0108b7b2810795f071062affa10417fdd10192e050ff55c860fb8f4d20f88316b0f42a8690f3140270f1cf20e0ee923de0ec3d7fe0e82c5020e5eb6950e4af7f40e12d0c60dec846b0ddcaf3f0d91d9e70d8b81c80d4400f90d43a3f10cef012e0ce315950cdb57920ccc26140ca0fbfc0c583c630c54180f0c4dcfbc0c14bb0d0beb60e50baadd750ba649e90ba61df90ba06c890b2f437b0ae061450a9f8a560a87e44b0a7475450a40aa7d0a3f87cc0a2fed650a19bdaf09fc6a7109cd784109c2bf3f098bd30209850e1c097b12e80971495b096a5f24090c66c908d5321008d0cc0708c23c7308bed25b088836510854ffe008530553084929f6083f43e20833409a0832f56b081fe10e081658cb07d675c0077f49e5076ca28d074b566a069b7357068de816068dc31e0629263405e22bc105c8c77605b98a87059999d304fe448f04fbc2c004fb878604f91c0d04c89e7b04c79ce104c07e6d04bd8dc90492a49704862068047df5060442081e04318f270428075203e0ee5703c7ff7903a30f120377b8e003706ad2033fb72502d114f802c6ad3602c2368b02a350c9028366e102804cb902544fb60230556801bd0b9f0193f779013f3baa00e9fb0300e5eb7f00d7f96900c67e0700b7863900af828500928fb0007905480077aff0005ad55f0055d82b002f31e2002821280016f6a3
  | 7 => 0xff44d2b9fef6e12dfe62d3dafd8c5ceefd5a0240fce075f3fcbcc05ffc62805cfb5cbe43fb5348adfb1118adfb0b711efad7950bfabc819dfa60fd75f9d94f49f9a1f2bdf988adacf9657dccf94cd4daf94c1cb6f906f610f898e711f88937f4f87d64eef84eb029f7ab6ad4f7a1c160f73d221ff7322609f6d759bcf6b67267f6240432f60206f7f58fb5c1f5678b08f512793cf4e57086f4cd10c1f4bda3acf477c46df40e186cf3e60f85f3e5df8cf2b95422f29f7c11f28026adf2437507f1fb239af1f8db60f1e74037f1cc9685f16d7701f16692f7f158c585f133a844f0e5b6b8f0de09b4efede759efe94778efb1eaecef9735b1ef118149eefd874cee5eac19ee5155e7edb1b98fed93fbc3ed707824ecf72a0dece9cc96ecdeb0efecbd5a7eec9949b0ec6eee22ebc824d4ebbc4e5ceb90c848eb82bb1beb3baa65eb22716bea72e15eea6e12afea644922ea45fed7e9f607b4e98fa4c2e95d3aa5e903685be8d56a4ae8b02d2ce82cdd9ae7a0ae4ee76f0d30e70b68a2e7014ec7e6e43824e6d52b88e6abc3a6e641fdd3e5d4e510e5d1ef20e5ba9ca8e55128e5e50d7f7be4f71ef0e4cee289e4960ed9e432b6ece3fe679ae3d615c2e3c414bfe3a0392ae35b95cfe355cc0ae33edb99e322745ee3226a3ce24542dfe241f370e19fdc5de13bd52ee11bfcbde114aeafe112ce7fe0932b5ddfed9210dfba689cdf3017c9df00f3f9de858394de16351cddd375bfddaddeccdda205bcdd0d6187dce906d0dc7b19c0dc5da271dbca94d7db781e9edb6a5528db601985dac8f620da288bdcd9f65c81d9c9eeacd98f83d9d886659dd884849ed8318038d804740ed7a97233d75f6e23d74a49c0d72bf4ecd724a6ded717107bd71703fed6d14949d659bef2d5ed3d25d5a84eadd59acbb3d5777f4fd54f826dd53dab84d539919fd509f905d3c595bad3be16edd38758cdd38710fdd30ad248d303843ad266b747d25992c3d1e2501ed163c3d9d10fc8dbd08a357dd0630adad03ffce0d012429bcfee6876cf9cb457cf734116cf65a7aeceed01cace924123ce45f77ace248592cde7b88acdb96a62ccf12649ccdfe7accc9c29bccc39c081cc33cc5dcc333bf3cc1e2853cc063bfbcbdebcd6cbd7ab87cbb8c437cbaac3e2ca735a29ca48a79bc9da24e7c9bfaea3c9a7123ac9769586c94d4fcdc9260b72c8a42912c876af76c8698af2c84ac108c7feb2b5c7f2f35cc7e1eaf9c7cb2ee0c7bd11f6c6e1a00bc69a2dacc66f69b3c64135c7c5e0a610c5c82712c5837d5dc473a5e4c448684ec3185e27c2790b08c22969fec19a94bdc174d3d2c1523b8ac0de4ee2c06db470c043f556c03bacf5bf8d1981bf8ad147beff6ce8becec49fbe926a02be72863abe4c6ee0be4017ffbdfcb28abd1671ddbcfea857bccf3fffbca37730bc69a333bc5d54f4bbfff44bbbfdb118bbc9dfa5bb957394bb7b1a49bb45dd24bb3b276fbb3777f9baa9a9caba4da9feba499a3eba2617d0ba0a1abfb9af3733b977846ab8b4d3a7b7f7cd73b70f8d51b6f6676bb6af8702b6a899f8b68dcb7fb66a7f1bb6676031b6540c30b5d8588eb505e5c3b4c1c9f9b489712fb488bb00b47a10c9b44990c6b43aaba0b399aa94b34c928fb2ff8750b26d4d23b1d53e96b1a1f8aab19ef0ccb1716b73b1316137b116944bb10a0b25b0e7c1f1b0d6ca8ab015361cafd738c6af877c99af4e28c6af4c2aeeaec72ecdaeb537e1ae9037c3ae750d39ae4c2a7fae34296ead7f87f7ad740f07ace47817ac9dc3aeac865e5bac7dea77ac366c1dac17797babc1b3fcab6fec3aab6659f5aaea0afbaab2ae6faaab13edaa8a08f8aa5d908caa4f3c8da98d3584a95c8abea8b3b819a87e8794a87ca10aa86b9e38a832717aa7b984f2a7aabccfa73d54a6a71e2207a69697cda668e654a66653e9a62815aea62334eea59cb14fa53b681aa4f6cb37a4537a3ca40b5df3a328373ca2fee954a2b413fca2adbbdda2698137a1fd91a7a1765224a13bb91ba136f522a0c8580ea0c2a69e9fc1c46b9faa1e609f62e4929f61c1e19eefb2569ea1bec29e8c99399df76c259de476889de10c709daa70669d94880f9d557aaf9d552f809d421b239d04a4989cef74759ca183fa9c8edca29c6d907f9baffd339adfd8b89abbd3e89a207ea49a1dc19b9a1b562299e2b88299b4deac99a85a7d999831e29953c93c9903286c98fd220298b16a00984f160897e8e74b97a286ce97850658977689cb975b728896cb585a96b8015995fa337e95d9c04e95d1bc9a95b4c9c5959b3f5d95717244953930b8950a557794ffaa85944b1b6594042ff593d32bae93c366ba93ba689593b934cf9355fe91922cb86f92256a61921a2fb191b099f690de87e190b8e6258ff8e68d8f83378f8f4ef50b8f069bd88ef474958e1df9958db27efd8d8375938d70ea438d5463068cf70e818cdb50898c9f6be58c9158af8c3bd58c8bf7b2788bce8b818bc4c1f48baf59458b4928e78b423c598ac53a0789915c59898de953896e77bb895ac50e892750bb88ba2de58878a420884843c687df9fe587a39f508736aefb871b157a86a3207e868fb11b865fc67985ea531185d0042885932fbe853f0329841512e184086c7e83ee2a0983ed4d728380e27283741c73836a4e7582cedb79823dd17d81d7a2da819af12f818a1c2f81720d1a814e0ae280fef39b80b129eb80857b2280516a3080357649802e6cf37fe731087f9e12ae7f898db17f5fbfce7ee68eea7eb3922a7e73f9087e01e1fb7df7a4647df6c84f7d2b0da97c9fa94a7c80cd887b95d2837b73c01b7b679ef67b1f45c37a7070157a250b107a18544279e61c1f799c1f7e7988f1c17911c3c27909eb05789e6b49787e86a67878062478670ebd78547f7778448e76783d09d4783a5b94782d30cc754728b6750fcc2a74baae477474cf7d74079c9373f849d073d7953c73aa8c86730f7c0b72ab2b8572a2c00e71e6ad4f719d058b708052a9705942857034f0b8702116696fe679ef6f53e8f26ebbe8936e87fe536e6447e36e567b686e50d9fd6e3ec91a6e09bb1b6df21fe76d9eea116d6e10a66d66b4cd6d4e595e6d45d5ea6d1b0d3b6cfe65a06ced3f156c90868d6c7a479f6c77ce336c2f7ba56c2ae6616ab6c9dd6a88401c6a816a5c6a66dbaf6a54313769fd242c68a09ca1687e7d8a6871ce9f6854c0c2679e873166a7d113668f17e96657ca666633eb49663202f5660f713365eaa4d265e8e69065e10bef658acc7b64b71534647fb8a8645d4e41641e483f63cb91f663c17648630e87bb62caa2a662b28193621ac6d761dd114c61555ca16128761560e7f47860b598a9606b2142603bf6765ff03f275fe118bd5fd9caaf5fc336715f7492fe5ef1286c5eda4e3b5ec3d5705eb2fbfc5e9e9da25e48458c5dae7f605d2434f15c9891bf5c89d62a5c82881c5c7715a75c41fb245bc36a215b636fe15b1141d95ae658ed5a958e375a8fb0d75a88f6025a6983e85a61182a5a1e87c9599f09875946a6d858a63f4c5856e03d5831ea365820d88057386e44566e8e33560f65c055a2132b5584c106556e1a7e551c19a5546d6aad540567ae53a20a50536c840453174ba051736810512aaf9e511eaec35106125a50d2801d50986293503c00dd502e7ff8501b278150191c3950006e084fa740a44f6fe4184f4f517d4f1c12164f1ac6354f0f13064e52d6d54dc76c304d7926ef4d52456c4d2c5c504d04f8dd4cfd80504c46eef24c05eeef4bf9c2a84bf80eea4bf2749a4be0eee44ba503ac4b7e12ad4b7175404b6331734afad8f94ae06a974a13e41e49b400e048f994dd48b3428048b13baa47fcbddc47f2a108474c9643472e156546c5857746a85ac245e6755e4547fe544339084d431d39bd4287381e427034624256e72142280fab421af5f541a8987541839d54415c40ca4133397940bbd6d94093f341403c0f6a3fcd4e073e81a5f53e1904c13db993513db30c503d6e9fa93d3758ae3bf877f63be8714f3b888e033b67fb683b653ef83b63c1a23b388be73b2270f43b10bc403af8aab43ac669353a7403a63a72c0c23a28bece39a548673905a2ef38f065b9383e2252383ca06a382bd12c37e6947c37cb2e6137bdad9737b890a437a356c137a06ccd36e9ee1836e8f3b636e2a00a367897ff35dd463635b9567d35aab0d3358ae7b93552e77f3516e16534e55dd733976e00333f2cc932490b1b3211ae8f320faf4d31fba4ec31bc2392319886323168bda5314dc2e9313b998a313137c33090b3e730798861300212d22ffbc3462ff6946d2ff619a42fe7ea362fca33b32f96d9442f4e80112f0860162eba6bfc2eb0e97a2e1f5c1c2dff98b22ddb6f8b2d82350e2d77638e2d7150222d552c582d17a0a32d0fd2172c55cb572bc93d6c2b62dfae2b5d768a2a8f01962a2b75f5299b90eb2988c1d62977ca6f296d557f2922a27528efbda828e5a0d42848cb80282fc2d92827841e2821a6be281c3d9a280b9d1b273b1adf272f8d6926d4336226962b35265826d8262087dc2618db7f26120b01260ba40125c00a2424fbeb0624b801f72460327e24554a55245050b7242f544b2428d5f224253ff62400841a23eb67ba23d3b80f22d079f322c708f922b5b023228992bd2285b5b622769d2022012d4e21ff609421f0e85d2195ef1b217acfd5216b916a215a0bb42101aecf20f88be6200e31a71fbcf0d61f9da3f81f995c711f7937601f57d6b41ef599031e86e06b1e6cf2ba1e2a587a1db812f71db4ce561da1423f1d3ba2131c2b8bb31c23fb3b1c1b9c301bfdaee01b56be831b2f9dd81b17f7cd1ad4765f1a6966d81a5d8bc3198bb88f19846a8118e64f8218e58f4e18aef2f61896568d1886954f1859d51318591cef1807b10a177be898177b89991742bea716b86b0d16ac564916ac403d1667a2ce1645399b16441fe015d5484f15cac6ed1590745a14b2726c1479e5c5146572ab143a50a9141f7975134b7c4a1310603b12f30fbe123931c7122b464f122791831183d775113faf651122a3321089d91010417fdd10192e050fba05920f811eb40f773d350f6efe730f4575c50ee923de0ee1caa10ebe59980ea64ebc0e48538f0d76b9910d02e7290cbc4e780c742b930c5bbcda0c3606430bf1b4cf0ba2dff20b9b91e40b6e2d730b52149d0b12d9f80af110fc0ac94e950aaea1f10a9f8a560a852c180a78773e0a7112e50a48022409cd784109b3f2be09850e1c091a83ea08f9f14f08dec3b0089b2bd4087f8a6f08340f260816f877081658cb06adae870699d13f05e0317a0554cd1b054fa37e05435083051c45d404dc512804c79ce10493446203dbe2c2039e37fa0385493e0378b582033ca6ba02d114f80288eee702804cb9027fc3d50278ae9b026bb5090230556801fd8a8801344b5000928fb000809fca0028fcf60021aee8
  | 8 => 0xf9d94f49f9a1f2bdf512793cf3e60f85e5ba9ca8e11bfcbde114aeafdbca94d7d7a97233d25992c3d08a357dbc5d54f4b977846ab68dcb7fb47a10c9b34c928fac9dc3aeab6659f5aab2ae6fa40b5df39fc1c46b9eefb25697a286ce96cb585a95b4c9c58f83378f8d70ea43871b157a868fb11b7df7a46478780624663202f5647fb8a8612876155b636fe15098629341a898753fcd4e073b888e033211ae8f300212d22e1f5c1c28e5a0d422769d201e2a587a1896568d16ac56491089d91010417fdd0543508304c79ce10378b5820288eee7
  | 9 => 0xe5ba9ca8
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0xd42140000d52140001222420001c1241
  | 5 => 0x3964100022330400001735100005110400010235000019d20500003910300022e71300039f34300004121300050220500039931400022e6140001a730500005330100000464100018835000030d33200022e1000000233300001e934000003f3010003763530000041020005fa20300056e2140001751030000943030001b73510001fe1010001a321400000f33400035235300000c3030001653050004593510001a13020000c720500034f3350003dd2520003123040000fc35100034535300033c3150000d92030001e32300003363140001502200002cb10300032e32400032d3540001f8a020002fc2250001ce1010000f720300058a30500012210200030a32400030835300008c20500013e20400005f23100029410200014520400005d203000328a02000175b310005653050005393300000ae71400008c20300008a2030002342150001ad2020003e02100000ec21000013335200012e2030002dd3340002db3520000e310100053934000017510000002932100048d10000008a2050002c43520001052050000b62050002bc3540003ea3050004eba030000ff35000001e2050000ae1030003281030003cd3300002a83540002a53530000ed3510001683400003cf3040001f720300029c35300032025100013223000029335200041b20300017322100001e20300019935000002f2050000dc35100038020500060210000004321200027e3510005893040001183500000c8350000175b4100026e3530001f81030004b7a0300022f71000022e74000026835200026235200022e10100008920400025b34100035e35100002f20400025532400009f3500002503140001fe7410000083210002423540002413530002403540000163300001ce10200005110200005e20400059d10000022b35400032810000051b2050002243410000853500001bc1020000892050002b125200021a3520002193530002173510002113240000683500002013240002003530001fb3530000041000003013520001f33420005d623000004f20300047530500014a3300001e23530002e735100017510100000321000000f3400002883400001d631500002a2140001d23430001d03240001576030004842050001c732500015710300005e2050006323040001bf34200014810200051e3500005e77130001bd3130001b93510001b03540001212040001ae3510000ae1000001862050001a93410001a63540001a531400048d64100024634000013e20500019634300019334300019031400000620100032810400012210300011e33100048d10200020825100017e35100017c3540001e33130001f81040004e43500001e92520001aa34000001e2040005d510200005f31200010635000014635300004f20400013b35200013a3540001313430000542040003587400001263540000ae10400011d31400001b3500000e22050002022050002e233000010a3540006242030002812500000fe3540001862510001f81000000f23540000ee3540004313100002d93030000e63540000e53520005d5b210001e03510000de3530000dd3140005493500000d83520000d23530001e93300000ca35100014810300060834000002f2030006333100000072050000511010000b232400004731000003910100008a2040000a13520005173050001302520000933540004eb10300000330200000410100010923100000035000007b33500007a35400002d3100000773520000753540004cf3500000743430000f625100030c31400006e35400006c3350002df3050004dc30500006635200006535300006032400015d30500005b35300058234000035810300005035100004c35100004b35100003d3540000383540004b71030000c725100003432500002e32400002b3530004df20300002535400002135400001d3250002bf30300041b2040000113540002132040004c435200023c3040001571000002ae3500003863510002793050001cd3300003e421400012210000049f2140000511000003a02340004d91010004b7b320003d734000005110300062d1000003e620400005425300004f2520000391020001183300003a620400011c20400041b2050000322530001ad2040004703520000d33140000fd3120004fc3510005ec32000008e2050005522040000041030002733500001221040003a02100000ea33400000725100037b3510003432310002666420005de35200043310100016a34000000031000026610300008f3310002052050003fe2040000173410002993030000b83230004b7b420000e31040003ae21500014520300036f1000003a62050002451020005812050001673500001e72040001192300003ac3300000a52500000cc33000012e2040001f13410005393500000082230005202040000ae10200018b305000044314000407a42000407b0200018030500000b21100051a3500000db3500005402040003983140000313410004a22500003c13510001f81010002e33320000e22040003fc3500003b921000017f35000036f1020004dd1030003cd34000001b30300040710100053d3520002163140004fc31000015b2030005e710000052e3320004eb10000024b3500000313340002323020005343500001122050004702510004b71020000c12040003671010003b83500000e374000008530400010633000036e3520000103120004d135100059d10300014130300003910400036820300042335100059c2520003022150002982040005911030001f86030000ae7230004f03350001192500004b71000001b72200001fd3500002982020003203500001063400002563130003073130000041040000c02100003d83400002b120500049b3500002303240005911000001fe6040003e62050001571020001481040004ac3250000e300000023030400013c3040001226430001343240002982050001d825000002a2150004893510001183400001221010004833540003a02150000f63500002cd35100002a2100001ee214000433b130004dd104000328a040004071020003682040000723150001f72050004032500003b921400038f3510002a42130000e310300036a21400044d35400044a32400019b3520004773120001013510002883500001812500003483520004077410000ae6240000fc313000245a040001f72040004dd10000018e23000011220400022f1030000833310000ae101000367a140004173530001ac34000002d21000019222500019d2030003e732100023c3500005213150000cb31200001b3100001922200002463500002a23500004063520004023410001fe1020001413500001232100000ea3240002a230300001733100013225000008633000032a2150003a83050000b62040000040000003d2354
  | 6 => 0xfe714000026654000055250000362b050003833040000246520002f91000003ca3600000eb7040001a6b320000cd35000005273000017333000008236000001c6410001bc32300013a2030001ee10300002b1040000c621400002610100006a31300002410400012c20500001365100038530600003b32300007620500015e10000021834000017f20500001c1030001b13400001f02040000eb6040001ad71300011110200007271000001ce4000000b36000021d35200026d10300000c65200000a6240000442050000353230001a126000016ea30000003b410000942230000fd2160001531000001d61040000131030000fe6040000036510001d51020001c810000015e630000102b20000186b5000018ba210001d01030002b820500000c10400010210100020b10000000a1010001f4215000153b210000f83120001c81030001d5e0200006a2300001c0b53000186a500000fd21500001cf430001beb120000031040002023530000163050000036010002d53300002bb30500020031400001830200026c3610001fe3510001d5e320001fc3640000527310001743600001f2b3100032d2040001123510001be10300028d2060000eb10100002c30200000a60400012bb400001f6354000012314000052a4300001ce20000240103000119a4100000d302000167360000119b210003623050001e131000030c1040000ff10400004572300000130300015eb41000056a4000001cf400001b31030001813500001d67140001933040000223240003a53610000c621600002b6030000c12020001e3364000073303000045a420001867120001ad1030001be62300033f3250000552300003122140000fe20300011160400022910300009a7030001a61020001df10000008e36100039d623000119f1000021d1000000222060000f310000015e7350001d936200030634000000e3500000c6215000186b4000011910000023d36100000d3100001e5100000172721000332306000119e4000018bb530001132030001213310001232050000ed20200021d10300039d1050001144020000cf20400000c10100023f35000021e26100003d3600000b533100007aa510002bc3600001beb4200017570200009136000012bb500000d510500011b313000024100000140b3200018b10200032030500009d2060000942030000c710500018610300007410000017ab420001a672100038a1020001ae2160001c0353000303360000209103000119f410002532030003502030003b2340000072b510000bf1040000423010002d6230000153b310001bb3520002a933000026d304000242b0100036c65300012bb3000037330600022f10000005a35000012d3500002e420300020326200001c40300001a3320002402050001751020001b536500017210300012ba3000017f2040000597130002ed2060001d825000016e10100029b1020002f52620001b03620003853260001af36300011110000018671300000360200016eb5000001c4040000b836000000360300036c1020000d5a410000fe6050002632520000a7604000119b3100016e10000012d75000006da0200011fa320001a136100028e351000003a210003123060000061010000eb605000056a3000019f32400019d315000056b500002af36000001ce420002e42060000913040001e5b500001ed26200015f102000153b530002d120500015c1010001893050000a32050002e625100007a10000012f2500000a8350000045a5200001a32100012b71400036c1000002ee100000186b2000038b340000003a310000383250001727230001223400002512510001de2050000fea0300029e20500036b3500003133600001953530000b33100000da23000036cb41000148b430002393310000267050000d51000001866140001af32100003036100018d36200007ab51000186a2000018b35300016730300018a3650001893150001d060300002031500014c1020000823050001d01040001833630001c520600001ce41000140b5400015a10000018235100018135200001e35000029b1040001c810400000d35000018035300001c5030001cd26100026d105000102b300000a760500015aa040000741020000561010001727030001902050001c52610001726240000c12060001421010002d12060000521020001122500001401020002a520300006d10200006d1000001763610000123610001713540001c0102000126b430000d035000017036300007336100016c32500000e360000142e0100014e3500001c87050001693540003c720300004510100011fb010000e736000012d10300012b10300016436300010731000003a30300034b10000012610100002670300021d75200001c40200003f6030001613250001b76030002f81000002d626000012b71300015b36400006035000014010000011222000024062100015835200011f103000157365000140a040001563530001a4102000078304000045b520001d5f020001232040001e535000009420600025320500002b10200011910100014422600004610500001cf230000333030001503140000d1240000060b2100014e3630003332050001a6a0100032b710000119e2100012835000014b3540001d5f30000060a510000c7a2000011f613000114102000229105000060b310001111030001763600001ef2030001952620001af362000119e310001463240000c1204000052a510002f910200007eb21000114e1200011974000013f36500013e3310003b2360000024101000052b2100013c3530003627050000ffb4200000a1030001383530001b71000001983610000ac3200001021020000f3b54000022204000114e3200000310200013133200011fb510000601000000ff1010000ba3300000fe10400002220300017d26200012a32500005263000012731400012634300024060300010422100001310400012432100017210200029b7250000f31010002f332500012232400034826000024a2140003742030000521000002091050000e23030002063300000061050000eb10300011c3240002d534000032b7120001692610000942040000e110100036a36000038b3600000d5b5300015c10300011736400000735000032ba3100010d25000008430200026db040001f536200024a2160001163540000f3b0200011536400011333600011236400019b36000021d1020000d51010001103140002d53500001c07530000923030002406050000bfb4300010d35100010c3150002f73620002171040000266040000d126000026d7040000a32030001093530000c710200003fb500001e235100015ca420001e510200014c1030002ab36100006b36000001c40100008834000018820600007b350000060b410000727140000bf10200006f20400014b2620000e920600007e72100012a33000000c1000001033530002071040002c73600003b235000007c2030003142600000ff3420000573610000fc3650000d57400000f93650001d0623000052b410000f736400029b62300000aa500000037030001d13520000f436100015c1000001d0b030000f335400038aa050001d01050000f23640000f13520002866100000cc3500000fd2100000036040002b431500012b6120000ed3630000a71030000ea3350002d12040001322610000e73250000e63530000e53640000e436200029b10100006da050000607240000e032400001cf3100022830500005b34000009a103000202260000046a1000031c21400014e3600002b031400011f1040000dc3250000c231000038336000014ca4000038b35000007ab010000871030003c236000011e2620000d63650000d535300021e2060000d43530000d2325000056b200001943300001ef20400011a2620000d031500002230400030d214000060a300000542060000877030000cd3540000cc35200007e70400032ba5100007e1040000c93250002f8b500001d710300027d2050002dc2030001e62040003c230400007a1020000c4321000111a410001bf22600006db2400009a6030000c2362000060b5000023f33000030d3500000bf3430000037020000eb6030001111040000bc3350000bb364000240604000303340000048206000111a210000721020000cd34000031b204000037321000059b500003083600000b636200010b26100010a2620001283600001b221500002b60400014ca2000002b7020000af3520002bd10000007a6120001c01030002dd20300005661000002ba500000ac3210000ab351000052b2300006010100037330400015a75400023f3600000a63640000591030000a4315000006a210000a3365000119e200000561020000a131500006072100009f31500000136000009e3250000883500002c836000013436000009d35400021b3040000521010002ef31400009c3540000f310300019020600009b364000240b410000ea321000098365000046b53000026605000045b120000943650000cd3300000933640000eb6210003af305000119f210000ed2100001103500000913620000903250000eb10400008f31400007ab410000f026200008c3530000ee26100008a3650000883650000e926100008631500006075000007e6150000461010000451030000e1103000059613000082315000081362000080321000119f3200003f103000172105000114f120000383210002592500001d7b5100005263100030d21600006620600021764200013630100007b32500020d20300020700000005275000007936500031a1020001d5f01000075352000003205000073325000114f3100007136100002b10300006f353000045623000304f1000006d3240002076410000261040000c71030000241020001493600001bb2500000cb23100015a10200019b2140000393050001d7b3100027b35000012674300006836400001c10100003f7030001c8b40000052b530000623250000982100000683300000613520000aa3210000bc2610002b520300004230200005c35400005a351000006b5400005836400005733500014c6120000131010001ed21600013421000005535100039020300020965200005335200014c10500020765200019b2160000d036000003b20200000c10200003b2030000a761200000a1040000863300001a324000001ce2100023f3400000af26100000610200004c31500004b3640000e020600012c2030002832600000493340000031010001aa3050001d030300002a2160000bb31000003f604000207b41000046353000059b200001a23160002401000000433510002b036100004131500022f6040000403540001116030000b736000003e35100003d33200003c36400011d3510002c020300015a10400000aa3000015030400003a3320000393250001ec3620000383350001d075000003636400008f26200003436100008c2620000333260000323640000266210000892620000303520000fd3050001e562300012610500002e35100024635000002c31200002a35400002936500000a1000000273640002e9204000083262000025354000172b500001df65100011730200026520300002335000023120400002135100002032500000310000001e35200001d3150001481030000f37540000741030001e510100007210300011330100035624000001a3650001d5e010001d0b420000be2060001b7a020001df10400006d1030000163150000cf205000014352000119e24000240a2100014010400001035100006062300000a70400000e35100000d3510001ea31500000b3530001d710400000835400000736400003c210000006354000114f1000000532500027d206000111105000240a310001f13240000612610002ca2060000043540001f0203000172603000059a2100029e2040000023140001d7640000167305000126103000114e41000059a5000005210400035f3300001b3b4100013a20500005426100015ab510001f471000024320600007eb300001f410100018f34000004d10200010210500027b340000059b400001487510001cc3300000b82240000461020000fe1020001df62400006b20300004510400014cb400001f13120000a135000003f1000001d7610000018201000172704000052a530001a6b4200002d310000102b40000072b310001a63510003bc3200002432030001b71010001e572000011950100002610000013a20400017210000003b261000102a1000015ab41000060a400000eb1020001e135100021b36000001cf42000152a5200007820400014cb20000005201000026a2100005526000002b1010001ef2050001ad1020000e110500012c2060002d53600000c021000015a72500003f60200002610200011450200002410300002a262000135250000026a310001e620500029131200015aa01000140b52000019230000245a5200006120600000ab3000001c1020000a224000024273200024d10100020e26000001f2610001b371300031a60400035626000012bb200001ce352000194340000056a50000114e4000004572000002b61200011950300011c3600000131020000192600000ae350000029303000126b4100022631400024634000012ba40000114f300000c120500004e3030000f310400000c103000140b42000119e300001ad31300000a10500001026200014b36000038d3300000061030000036050001f4a3200006325000012122100000b261000062350000194350000172b210001145030002b03100000953120000031030000597100000aa2430001b9352000119e320000fe2040000032510001ee1010001c8615000140a0200015e63100007472400001ce3000001c50000016eb4000031a605000126b3100005b2400002dd2060001d6b0100014800000012db4000006b30400002d21000001cf4100022cb400000cc3600001a41010002832500001f2b410001ad7510000952320000a71010000eb725000114e3100019c2030003342040001932040002451010001526230002eb1000002ebb300000d510300000320100001ce3100007d36200025f1050001be723000085231000059a2000014c71200001f360000115203000102a5000005233100009420500009a10500015636100035d3540001f46100001d035000014cb3000035c3210000da2130000da33000017f2030000bf103000152653000245b5200006e351000374a0300035433500006b32300006a32300033930500001ce1000014cb31000275f4100002521000022c10200002bb500001195020000d426000007e10200019b21500011b30400019c205000153104000275e410001f2b5100012a350000046753000059b300002203130000f3b510001f13620001613150002754020001261000002c371400039e23100021b33100005232300012ba200000721050001145010002f96030002196030000a76020000333040000e73050002191020001e1361000059a300001a6a020000596100002d72210001583140002203120001103300000453120002ee1030000443030000f3b4100012d653000060102000330353000145320000114e100001a6a3200014ca500000c62100001266510001f0206000140b410000a77150001d820400029b1000002b820400038a10000005910500015aa050000a32040000d5b5100002b7040000fea040000561050000cf2060001d672400010a216000151205000275f320001d61010001d07130002e92050000b52310001145040000e1b01000126102000060b4000002d32100008c34000031c36500004d105000110360000158351000275f3100036210000000731000029e206000022334000074104000304e100001b371500001cf210001f463200000675400020b1050000eb100000114f200000a3206000304e300000d5b310002d920300000f2030000ab25000000130400003f10500022fa500001bea52000072a310001146420003b9250000111653000002240000056b4000001730300024d6100000353300000b0305000308362000121321000186a30000003a0500014ca300001ec2120001d6b51000140a05000015352000114e200002bab4200000d21000007e7230000fe60300002b1050000883600001a6b5100014cb5000026520600002610500019f3140001ad351000021350000059b210000241050000266030001f2105000119f3000005210300024320500022cb3000020e25000001ce2300033c3100001d66340001a6b4100001c1040002673120000072200000607250000f8362000175b3000004d10300014c6140000993030001e51050000a770500000370500031b25000006522100015aa0300014ca510001df10200021960400001310500004510200013a2060000607230001d01000000bf00000026120400000c105000059b51000060b300002d625000000a1020001d71050001adb41000186a400000e16510000f31020001be1010002a9360000003105000111204000275f0100012c2040001043210001e57500000823040002f8b400000eb10500022f60300012d1000001be62000021f7120002b820600011832300028f1030002af35000000370400011034000028f613000072a510000e110200006b3030001f4a150000a70000001902040001c87030001beb52000035230000275e0100012d70300016d32400000ab500001a6a310002c7352000286104000003a51000140a030001003240001ad10000014422100004d7510000a7614000175b4000011f71300001c5010001f461400038335000000ab1000030c7120002323500001093500000573150000bf652000119f20000240a0500030b20500002220500011fa410000aa3410001b71020001d7a4100017f2060002bb31500027510200002670400000ab20000102a400000061040003062610000f52060002b23630000f821200003fa500001d0b500001583610002ac361000275e020001116210000e110000026d1010000a83120001a41050000eb70300008635000001720100021fa3200011f6120000e174000001020600001cf300000a76130001d07030002a73520002ee104000052b310000c93150001d540200000a721000111a0400024d61500001c50200007400000018661300007200000021f715000056a2000011b36000014c7100000fe7040000bb220000056a100001df72100005730100009a65300025c31000020f3500000fe20500022cb5000038f10000003330600000ab210001232060001d5f310000a71050001f020500001cf1000027d204000245b120000b53300000c231400008936100006000000017510100014ca3100018b1050002eea5100002b6020001a6a510001a6b5200005900000007261200005600000006062400037b1020001232030001a6a420000e1b400000520000001a6b0200007e1000001d5f420000871050002197030000eb7050000eba2100011c340000059a4000017260400004d00000007265200007e7050000ba2300002432040000c236100007e10500003d3040002323600002ca26100030cb020000061000000450000002c726100022f10300027f2030003242030000f821300036210200002660200004d6300002bd1020001a461400035e10500007410500007210400006a2130001d5f4100006062000026d1000001813600001a410000003b20600026836200032625000008e31300006d101000059653000111703000102b5000001c4000000e636000015f10400026433600005665200015a10500039d10000002b0000001a6b31000210b530001527200001d5a210001943600001a6b0100007261000002600000015a72400002e206000013b4000037b1040002b126100006010500010c30500025b3240000fd2140002191030001b310100025836100011160500020bb5300015310500008833000002b10000005910100008b32000001c0000001e92060000561040002503640001d5f2100020f3600002f8b30000242b4100004565300008e35100001cf200002632120001d5e210001adb5100020b1010000fea0500003f65300004db3000000131000024836400037b100000247312000114e300003792400000cd3600001eeb5100004d104000056b3000033230300036210500007261400001c50400029726200000c00000023f3240002e92060000762030001d0b4000000a0000001cc31300000600000010036200015ea5100014010500020636000015eb2100003f1040003b53060001ee71400002b653000003000000186b5100007ea300000e134000037460300011f1000002c43500000b8240
  | 7 => 0x23a60000023b40000003b4000000710000000bb40000004503000014f42000023b30000034b5000000362300002a102000001a50000002651000001b5000000871200000e500000003b10000001663000000b41000000b1000002bb4000000036000000066100001f10000002a606000008a3100002ba50000012a6000000da6100000310600001f605000002103000002f40000005b21000020102000001102000025a5000000da4000000db6200001f10200000010400000bb50000019a50000013e5200001010100000b72100000c100000003703000003305000011401000008404000015604000014714000002400000022a6000002ce5000002cf3000000f106000001b4100002d50200002d405000002f5300002f30500000840500002ea3000002cf2000002de2000000130300000ee5300001c606000008e53000007a2100000361600000e104000001a4000002c50200000840100002c40400000ef4100002371000002de5300002fb0500002a20300001c26100000610000002de5100000d100000031b50000015605000011f3100000360600002fb40000000a1000000ab4000000176000002ce4300002910200000135000001f60400000c60400002ce4100001210000000131000000ef21000008e5200000db6100002ba6000002a20600001b26100000440400000850400002b250000017a03000029605000008a5100001a102000034b3000000d10200002224000001df10000013f52000018604000028a5000000450000000c10600000ef50000013b4200000f70400000b10500002610200000630400000ee50000004403000023b20000005b51000014e0200000e40100000840300000ef43000019260000009603000002f5400002f623000016b60000012b5300000a105000023a2000002361000000f606000002403000008f31000005b5000002c000000008f3400000970500002de5400002410200001b60300002bb50000000a21000029726000004504000008100000002405000002e3000000970400002aa0300000450500000571300000ef31000005100000009105000002e52000023a5100002c505000024b30000002500000017a0600000ef30000008b5100002770500002b650000003706000008e5400000762100002cf10000013e3000002aa0600001860500000440200000ee5200000d723000017a0400002c651000022b5000000db6000001ab50000016a40000005704000034a2000001ca06000011101000000a50000005b6000002ce10000002e51000002503000004f23000000b60000002504000007105000004f24000001360000011e01000001a6100002df2000002b66200000ab30000003b21000008f12000005623000000b40000006101000016360000024725000032b40000011e21000008e3100001870600000c70600000960400002b104000002402000023b6100001e102000005105000001b40000004105000034a40000010b14000002f50000004f5100000370500000840200000d72500002010100000fb6400002f10000000ee20000004f50000002f2300001010300001770500001060300002f705000007a0600002770600000ef5200000660400002f70300001eb40000000a2000001b10000000f10300001ca6100000760300000eb42000026726000032b50000004f31000007604000001b2000001a350000004e2300001760500000e101000002e53000007704000003b2000002ba40000008f4200000310100000210400001ba61000002f41000001105000000a30000021a6000000672100001e705000000105000001b10000004e3000002472600001ab4000000440100001e72100000c605000012102000004f54000022a20000008e5100000db0100000c705000022a4000002866200002a20400000ab6000000cb6400001eb2100001b102000004f20000029106000018a2100000d103000023b5000000bb54000019a6000001031400001a101000014f02000006704000000a60000000b6100002300000001d50200001d50000000f364000024623000022710000002f10000000a41000025662000026100000004f41000027105000009703000014f30000023a3000000ab5200002264000002670500000aa5000002610500000e342000002401000022614000002f43000025104000022612000000a31000005b20000017205000016102000004f4000002462000001de50000016b40000023662000009b5100002bb60000018606000022662000020000000000b2000002cf40000004a1000001f000000008f51000024105000013f40000009103000003100000024b4000000a750000020100000023101000022b40000002f31000008b01000022105000012b60000004f1000000bb3000000c364000004e10000001b6000002aa0400002166200000c60300001560600002ce20000008102000006b60000022b3000000b354000022610000011f0100000ee4000001e000000016101000010102000007b5300001d000000008e02000021104000006705000020663000019b5000000f101000006b14000003603000017b6200001f663000011f20000000b21000008e3200000861200002df3000002eb6000001d63000002261500001d50500000610300002010400001f10100001510200001c621000019b30000005b54000004b5300000170300001b20600001e623000014e0400001a000000008b4100000660300001d651000031740000017b51000014e5000000510300002a60300001c66100000410100002de5000002bb20000034b6000001e101000007206000000b3000001db3000001a72100001d10400002ea40000034a6000000d10400001c10500000ef10000000100000012b50000018000000017b41000004e2100000c10300001b66100001510100000ba60000003b1500002eb3000000b10300001a66300000735300001d50300000b261000001b51000002f2000001df5400000631400001b104000000b53000022a5000000310300000570300000c70400000210100001572500002a20500002060300000770600001a10400000110300000a10300003134000001df40000017000000000101000019660000018663000016703000034b4000002d100000005354000004353000002e2100002de4000000db4200001ab21000011e03000005714000001613000019104000014503000018101000016000000014401000011e40000009104000008f5300003270300002eb5000001350100001340400000071000001375000001766100000810300000da21000014e3000000a100000014e12000001b2100002eb2000002f360000013e4200000bb6000002ea20000003315000017102000000a5100000960600001662300000710200000135100000ab50000031b6000001862100001c60300002a604000022b6100000035300002960400000726100003110000002f760000016100000022a30000006102000001721000004f25000022b6000002aa0500001d40400000840000001610500000f102000012b5100001b604000034a30000008f5200001450000001d40500000f705000008e42000005102000016b50000015000000004102000004e4000000c606000008f0200001de5200001150200000d30100001d403000015624000012b3100000160300000061000002bb3000002960600001de10000008f30000008e1200001300000001de30000002f2400001a75000000f60400000d221000014e14000014505000011e20000012b4000001b606000002f52000014612000006b2100001060500000d60300001de5100000b100000004f53000013e4300001350500001d50400001562300001d400000012000000003104000008f4100000210200001465200000c10200000a350000007606000024350000016760000001104000004e41000000102000010705000015105000000261000014104000014f0400000760500000ca2100000aa6000001d402000011500000000a4000000ba61000004e3100001310300001266100000ef4000000d10100000775300001df2300000830100000fa2100002d74000000f60500001c60400001df2400000e40000000e404000014f54000006714000034710000002f5100001df3000001350200002a605000012104000002e31000032b60000004f43000024100000031b40000014614000013f53000011504000004e50000014f5000002de3000001010000001720300000360500000ee4200001df2000000ee4100000575400001de54000004753000002e1000000a102000013e40000008e0400001c102000011641000008e50000013f50000013f30000004f2100001110300002fb6000002d500000011f03000034a5000001000000000910100001a100000004e2500001f60300001b10500000aa3000000f00000001a105000007a6100000f62100000371500003461000000810100002060500000175100000e000000011f43000017a0500002ea50000002e20000014f51000004e2400000075300000f100000005a6000000770500002670400001720600000f60300000ef2000001c60500001440400001910500001ba06000013f54000011f40000010663000002f2100001810200000ee43000013e1000000e505000004f3000000f623000002e2400001720400000670300001440500001eb60000013403000010105000014e5300000850300000d00000001de4000001340500000f10500000e651000034b2000000ab21000010a60000022b2000000ba5000000970600000c000000017100000013e20000026703000013e51000003102000002e2300000210500001710500001340200003210000000b000000001106000024b5000000d62100000e10300000d703000008e3000001860300000010600000d623000023b60000014e52000015a2100001560300001450400002060400001610600001450100000db4000001061500002ba2000000a000000020a6000001060400000e50200000d663000015621000000a61000014b51000013e5000001350300002670600000ef53000013504000023a5000000c621000024b6000002960300000bb21000005603000004502000011403000002e5400000b66100000440500001f60600000d10500002df4000002e710000014403000001a60000018100000000b5000000110100000900000000ee1000000850000000c10500000010300002a10000001140400002ea60000024750000005a6200000b102000005a5000001ab60000004e53000013401000011e4200000a66100000db41000004e5100000800000002cf50000014f3400001de2000001df5000002ba3000001c20600002df50000014100000015100000013f12000013f1000000a10400002f303000013f1300000d625000008505000002502000004e2000000240400000700000000966300002b710000002f3000002ce4000001a703000011e41000015106000002e4000000600000000ee30000014e54000023a4000001150300000076000002fb03000014101000001100000014f1200000910200000865200002ba5100001b605000013e53000002e4100001310400000ef5400002e610000003b05000031b30000000b51000005000000004000000008104000008f04000012b30000006b0400002910000000e40300001140200000910000000d60500000766100000d71300000da60000003a4000000666300001210500000e40500000da4100002eb40000004e54000004400000005721000001b03000003721000000b31000008501000009605000008b3100000710400001760600001e100000026101000011f23000017603000002b4000000e402000008f54000013e1200000610500001c10000002ce3000000f70600001110000002b610000005663000014402000014f14000008f5000000300000000a721000013f20000002000000001750000002e5000000770300001e703000001000000017604000002640000000000000011e4300001ca2100000510100000ee51000004104000013f4300000e50300001471200000e504000002e43000002505
  | 8 => 0x501000000404000000e42000000e40000000000000000e43000000505000000650000000103000000502000000f53000000f54000000403000000405000000e51000000402000000e50000000503000000504000000401000000f12000000f13000000e53000000104000000f40000000f20000000e12000000400000000f43000000f30000000e52000000f52000000b42000000100000000e10000000342000000f14000000f51000000101000000f42000000f50000000e30000000e20000000f32000000742000000f10000000e14000000e13000000105000000e54000000102000000e32000000500
  | _ => 0
def Z_I (s : ℕ) := bar 251 (Sgen 251 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 4 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 4 0 = true := h_4_0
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
theorem h_5_450 : span (Z_I 5) 96 450 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 546 0 = true := (@span_join (Z_I 5) 450 0 96 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450)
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
theorem z_6 : span (Z_I 6) 1650 0 = true := (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500)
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
theorem h_7_900 : span (Z_I 7) 74 900 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 974 0 = true := (@span_join (Z_I 7) 900 0 74 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 53 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 53 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738253577558475008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 251 9 (fun x : Fin 6 → Bool => (14738253577558475008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738253577558475008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [13, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 10]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738253577558475008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129823__k10

theorem PEqualNP.Outside.V_meta_129823__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738253577558475008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738253577558475008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_129823__k10.upper, PEqualNP.Outside.V_meta_129823__k10.lower⟩
