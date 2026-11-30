import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107976__k10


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

def rows_I : List ℕ := [9, 10, 11, 11, 12, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 33, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 42, 42, 42, 48, 48, 48, 50, 50, 50, 56, 56, 56, 58, 58, 58, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 96, 96, 96, 97, 97, 97, 97, 104, 104, 104, 104, 41, 74, 43, 75, 44, 45, 46, 78, 47, 79, 80, 49, 81, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 57, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 41, 49, 98, 43, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 41, 44, 43, 46, 106, 49, 52, 112, 51, 54, 114, 57, 60, 120, 59, 62, 122, 80, 81, 74, 82, 98, 75, 83, 99, 84, 100, 85, 101, 78, 86, 102, 79, 87, 103, 74, 88, 75, 89, 105, 78, 92, 108, 79, 93, 109, 98, 100, 112, 99, 101, 105, 113, 105, 106, 108, 120]
def xs_I : List ℕ := [0x7c71ce3388924bc71de66d99b65a1e38e719c40000e38ef336ccdb2d, 0x84925fc3f38e39f81e7871e1c79c000007e1f9c71cfc0f3c38f0e3ce, 0x1097e0ffc012495ffe07f81fe07e0003f07fe000000fff03fc0ff03f0, 0x3d07ff24093f03e4924fffe0007ffe03ff80001f81f00003fff0003ff, 0x22224a4952fffc092497ffffff8000000000001ffe000003ffffffc00, 0x3ffc9092a43ffffffffaaa4aa92ebffc0000001ffffffffc000000000, 0x3fffffffffe49212492555b556d15fffffffffe000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x2
  | 4 => 0x1b
  | 5 => 0x11d
  | 6 => 0x59c
  | 7 => 0x483
  | 8 => 0x46
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0xef1c9368cc7e2f5d
  | 4 => 0xfde2571afd358040e45e9b8dd175805dcd4eef0fbecf1b22a8109a69a1025f878f431fef8efb49858a0ad7f187665ba58552cef97d4523636849d6056511667862904c0061b6e5975c995e8359291104556d9d764cd98c6b4c4e9c8b3f18818c29b03880259e94882471599f
  | 5 => 0xfee4f66cfdc890d7fd95af5efd6d4885fb5aac38fb3cf55cfad1c40efab38ee1fa497ff8fa39e0cff938eeedf89d5d6cf892550ff844622df7e79e4df6ca992ef5fc39faf51a5fe4f4c408d7f4bfb41cf45a1114f3c21a1cf374b8a3ef9b88ceef873f53eea2bf05ee8f75d3ec864ed9ec75290dec2d52a3eb44e36deaab63a2ea86bf6ee97567b8e90a7262e85da758e7f501c5e7b76e27e66418bbe5ff7ec9e5ae445ee5041df8e4cc9ca2e187b310e0c6a0a2de427361dd7ad3cadd71a139dbaa2fa5da772c81d910a42bd867c47ed834758dd7e9c7d4d74f66b5d7051fadd6c69faed6a349b7d69a7409d634c891d5231d52d48ab0aed44ec6f0d412caf7d25d58ffd19abfabd100e46acfde3151cf9742d0cdb471d8cce8db48cbc3632eca17c53fc6aae653c672e9f1c641c98fc59c3bf4c570662fc53a4c7fc450f58cc41e1c0dc409834fc3fee6fdc329d178c0f5f22bbff3ce22bfc2551ebee8eeb5be88f3d9be7c71f1be041da9bde52a29bd63b51bbcf516b5baaf1e40b82a87a5b760cca8b71ea31db6f63175b65b1a22b5167208b3c9e8c6b17466ecb14bc8a6b0fed0c0aea860f3acee32d4ac1e060eaa51f115aa0386c4a8de07b4a84061d7a79f68b8a5c09ae9a5b6830ea29ac9c2a1b8aec5a1470056a13747d5a0a13ade9fa2a9bf9f54e87c9e0ee96b9c4a8aaa9aff52fa99c7d439998b92fa987f703395d6d1839578ec089577707f9475cf419454ffb592784ae890ddb3768fccf4ba8db2dd188d0c433a8ccdccc38bf8d2de8b49c28b8aa8c398893efb2087d1952f86ad89e484dce5bf845fd1e0843d51aa83675cc482f56e2b829e1035818a57f081481d69811cba7d80619c887ed6c31b7ece544b7ec672ca7dbd66c87c3b0b3a7ae194c5787188d8773604c676c9100175bced3a71dd274b70bdcfb16f9c3c306edc30c16c1e89de6b74c7d569049377685df99965ffde68645548de62ff965f62a0969062904c006026b9145fd5cae85fd181695fa829455eebf3e55dcc04495b14603d5ace890957c72705555c88395514a21054aadce3542aabf653793f4f5210bdce50db516350640f5f4f32ba3e4ef1943a4d14fd204ca22999497c126247eb2e4747bd5cdc46fa4fe046400b5b45d44daa42f9fbb542c77ba54190a4b040f6d78040705dfd4065184f400c6b9c3f54373a3f2f447f3ea68f9a3e196e4e3d331d5e3c8321203a91555439d75889383024fe380ea38937fa05a236e42f8536d3edaa343eeb2433259e79304ea2442fbf6b492f21d60c2c9066b02bc4432a2bc0dfc529ffe19e299452a228e24cb2279fd0c627131e1826ff5cd226809d79257941e5256dc1542523a1362449b51b2436f22222a93fda2209f6d0206d7cba1e5873751cf1e5d61c3e854d1c3db01a1bd332a71b9d4d2b1a97107b1916e87c17ced25b155b76181445cb7a1362c142124ed4711217b3be12175f75119e9979117c682b102c34b80f9813ad0e2aaf8f0d596cd60cde7e7e0c05a36a0a586f2509e4875c091c2deb0828ca7707f6987807617d9304be28eb045dd7f1034154cb02868dba023d0e7301959bb400e0d771000adbcf
  | 6 => 0xffec67b5ffe18912ffd37b82ffccd2e0ffb03781ff999035ff828d56ff5fcb69ff54ebb3ff5299d9ff490003ff03f47afeeab7e3fe790974fe6950f3fe467712fe17a7defd7c4333fd78c6b7fd22b90ffcfee9befca7852cfc9ee13cfc9c6aa8fc889a1efc5a3d82fc4f79fdfc0c61b5fbff51aafb40f289fb03ea35faae74c7faad3f21fa5b428bf9c73f63f95e0f4cf930f323f8d6e8fdf8b3ac77f8b2fdfaf894ce10f8879c3cf8652cb5f8315c18f8130dcff7a5dd1df77d59a0f773e973f768994cf6bd9c18f6979b78f5f837e2f5edfd6ff5b17951f596f794f57f9011f53edd47f536cfdaf5094aa7f4beb1f8f46e0870f425897df40e0ea4f3d76e64f3975f79f379e63ef30d307af2e7545df2ca4b39f2a9799df2293d94f2189ae7f201b7a3f1bd803cf1469c7cf120694ff100462af0d13ee2f0bf2026f0aa30cdf094ba73f08515acf07bbe86f05904a6efb95e67ef575a7def5400dfef364ccaef36349fef25af07eef88222eedf7caceeacb83aeea3d763ee9e56a8ee317642ee142e6eee077142edff987bedfca70aedf0c15aedb4bf5ded812a87ecd5b2d6ecc1bf8eec645efeec4ed5ceec3663caeb9e03efeb96d587eb6facdceb6f3d46eb414f4feb22541deaae6cbcea7d4615ea258974e9d0f153e8d16308e8cf96a8e8a433bce8453d47e7f73421e7ebc6fae7daccb6e7c371c6e7a1d996e768101be75e5b82e733aef0e671043ee66960a1e65e3c5ae655cd8ae64b8c8fe61842e6e5eccdc9e5811018e5108e5be507b6d2e4dbda7be4907befe45b4bd7e4574819e3830757e359dc54e2c4636ce2c11292e280e4b5e2223165e219ab4de20eeedde1a588a9e19b1718e191dafee16f5ac8e0efc304e0e4ac64e0d58d98e0a399eee09965e2e0741b86e0282148e01d206bdff90217dfd01953dfc2e616def5a376de535208de508940de4659ebde404222de28b128dd9656d9dd93a5a6dd888409dd7485cadd71a139dd576f1add446679dd258bb7dd20351adcffedbbdc9a96fedc85e6e0dc74cd78dc2ee039dc005d69dbf87be8db8ffce8daef6fe6dac00e1ddab4b9f4dab00450da9f8e1fda133c3ada0a4d49d9f21050d9af64e6d96d1458d964a08ad95e44e6d94e5034d8e2b805d8d0720cd8cfb0ead8c8b2a0d89efe29d8275af2d8139de3d7bf51add76bc3ccd76baba1d73c4f73d6c2e59dd68bececd688a751d664d722d663aa00d64c1fb9d5cb0b86d5a635f2d59e882fd57ec517d54dc6f2d537b74ed50e8306d4b5cfbad415c0ead3fb191fd3a6031dd38e330bd31f15a9d2fc4114d2eef658d255eb46d21e705bd205e466d2055235d1aa3f09d18cf735d145351fd12218dcd0e2cc3dd0ab434ad08c0cb6d01860e6cffb64b2cfe572d8cfbfa7abcfa2f67dcf6c2db7cf2de267cf0f3069cece8f27ce9aa555ce83a910ce4bf4d8cdc26164cdb03641cdacd0e9cd8e6bb1cd8757a7cd1805b0ccb493b8cc5a4a36cc0f9839cc0e39dfcbd78d7dcbccc00dcb6da233cb2954f6cb100dd9cafdc794caba127eca66a4e2ca63e779ca28ae0aca1a2f34ca17c53fc9de97b6c9ddff00c9910badc9832ca1c950f53ac95092fcc8f5d81ac8d744abc8b57d45c8ad324ac89c1551c87ff124c8694cf5c8147dd5c7bb0e70c7ae3253c79535e0c7754950c757a932c755ccf4c74c9334c72fa284c6ec1124c6e7789fc6444d1ec6369c95c5cd5a8ac5cd0b03c5a4fbb2c59002b7c578bf63c570662fc561bd34c5537d88c53bff52c519fac8c4dc3c46c4db06a0c47f037ec46350efc446074bc440f807c3f67789c331e786c30e431ec287f5f2c2310f3ac209ddffc1f7fc0dc1e8ace8c1b46902c1990999c19617f0c17ea7d2c17251ecc0735ba0c025ff61bfd29faebfd1d5ffbfbab124bf98416bbf73a519bf4ea044bf042ff2beeba4efbe81d48abe0535e3bd6ad917bd659e4fbd5f2ef6bd58c232bcf3ca3dbc9c1b4fbc9332b4bbeb47bbbbb22535bb996eb8bb88b32fbb4a0f99bafe0d67bae47468bac65e43bac513a1baaf1e40ba828470ba78c3beba3ac377ba2467cdba025239b9e236c9b9d14950b9bbd358b9af6f62b99c5e47b918db7fb8f40f62b8da7fb9b8cdcefdb8c3aaeab89e4322b811a045b7e3ec35b7c6fb85b7bd3d57b7af54efb77b94c9b7230acfb70065d8b6c86688b6ba337db6ab51cfb6790d79b643f01eb53b9797b53a2c30b4bc3e09b47353e5b45350f3b429a2d8b3e4eb61b3c545f5b37bbe9db349f417b311170cb296efc6b246ab2eb241c4eeb2198e79b1fe06b6b1f8c097b1dce601b1d8a54db1d82b6eb1c4762cb1c421e3b1afa2f9b18f1210b18e0b07b18c225eb16bc041b15cb514b1299a2fb1292a99b0e69409b0dc4170b0ac7ea6b09b12b5b0839509afd3a181af83aefcaf02f8ebaed32a62ae8c2e39ae6119faae52f086ae29490aae0a2ea5ade60878add771fdadc7849aad96187dad644b58ad5bc6e9ad515154ad470ecdad35e9fbacfbf568acb87ddaacac7474ac64c35cac40a272ac3d45f0ac25fb11ac239d58ac1de065abb42a79abb2a87aaae8f39caae48d71aaca66cdaac6a9fbaa8174f4aa74eb75aa5d39d2aa053193a9d432b7a9ba8734a9046dfea8fe9054a8fae403a8b84f9ba8868307a87e50bfa8223e16a80df711a7f7d73ca7f7cc45a7f1b9eea7c5836ea79af04aa7535336a742a24aa7307e58a70f042aa6dbb079a6d3ba78a6ae1b80a693fe9ba67176c6a642c70aa62e08d9a622c2e5a5d702c7a5afdbe0a5681c6fa52147fea51d3765a50ee0b7a405b8bba3f0d29ea3926809a33ea059a30656c8a2fd7869a2ee1739a2ccc5a8a2ca5135a28125ffa265ddc2a259bd76a2335028a21a6924a1e66291a1c1984ba183fc89a1470056a0f0ad1ca0bf8d89a0585c33a02c04d3a00bfb7b9fbc66769fac8c969f5bb3d49f0e7f939e6d7f849e5edd9b9e542da49e28e09e9e23b9089deb31fd9dd3ca9c9d9280ee9d793f009d597c1a9d4a12179d2838299d1a0af89cd02eda9cb2794c9c8640589c523e539c1ec6489c170be99bd898b89b2948999b1ea7989b076eab9a9cbfa49a3452429a05f20399f6426b99e8c3dd99e7e83099df9f44997160db995e583a993f7d7898710b2c9806895197fd0aac97db64c897c35e7297c2f27197642c5c9758e3ae97509a929746e488970961a79702d22796c8624d96a94f4b960868f0960554fc95fbe282957865b49569dbcb9542449494e9a2ab94b8efea94ac5ec094a1f36094761974941638a394116776940c5f3593f0174793eac4ef934859049323cedf93217b16930de18b92c9dcd092a6da739271d612925bfeba9242b8c292424554920e592f91e8d5ef9198b6d89170f4429134d63190e865e690dbae459098c0869095c58690913fb99069c5f19066650a9057a797902b29ab8fe29b5d8fb056118f8145078f65f5708f4af9008f4492e08ed29b8f8e8fc9fa8e622e208e5e484f8db6e5098d7aca898d266a088d0ebc3b8cf174678cd6d1f28cb5bd718ca5fe778c5fcac18c5c23238c53df2a8b0f00288aa9471f8a9b263f8a97316689fb7d5f89b8e71b89b2d0598995e77f897bd12e894656e888f2e8e388f251fd88cf3bd088bf3fa4887b9c3887f17f3e87ec07a087d3053487a1c4388772f83c87156dcf8709053b86c65bc086ad89e486958df5862d48f3862572e7861455d085dfecb485d6541685ac413c8507af2e84f588df84f1366c84dce5bf8450003e8403cd8d83d5003183c8241483a3313e837a151a835c80308324c66a8313b94d82c8dd6a82ab4b03829fca728282e3f38255aa54821bea3b812e2d578123dc8e80a6d4f8809e61bb807d42b08075f09380690fb1801e5b127ff4b0ca7fd495057fbea3067f564b9a7f3826e97efdc1a07ed8ec0c7ea1e7b37e031f707de842ab7dcf34297dbd66c87d7ebaca7d77bb967d772aaa7d49cc377d343cdf7d0611037c58e0d37bd82fb67bbcd98f7b98048e7b8a7c937b5df14c7b56f2187b39d5767a7b9aee7a52184e7a02017e79fc8ba9799ed8b47952ff457903e16a78d2ab9e78cf564978758af5785a12ab780c98e477e5cd1377e1380077ae58527799cbd977898e687786b36f774def2876f0a94376df870376c9100176b1e2207689d21e76500c2a7648f19a76023b2375fc288a7581e18975736647756966bf753551c67500db7974f2281a74db47ab74cfdfc57460c46574537f1f7434c5f174078d1a73f1811473ecc89873e0ed4673684b9c731a579972d4253e72c8f38b72b5e2bb720a1b7271e2150d71dfe86471dbd80c71b2a73e719d6e8d719231477177d498714f28517147821e7106b90170dfbf8270da500b70ada6dd70a3a72a7094ca607092ab387091425d70715985705bd0586fe710716fbfb16d6f8f5c796f8af3c46f80dd8f6f4968936f4405436f34c5276ef9297f6eae71496e81614e6e6fcced6e6eb56c6e15c3856dff00096dc527d76db1b9986da903d16da1d9ad6d61344b6d24d5ce6cbcb6866c7b45726c2f52e06af6bec36aed55086ac8ce0a6aa508066a8b75f46a77ff6a6a3474476a325c616a10879c6a0e06f969ca6cf96975b8aa6860729a6817ad74680f5580680e9bfc67ff90c667e1c5f367c32cf667a7067f678a78436716907a670eec33670d38f666e4588e66775b9566610a1c6656851c664e370966207fac660680ca65ee8c0265c5e8ce65884515657f362964f4945d64922079643079a1638e30eb635c4977632e6e7b6303ff6a62e2257c62d13c7a6287161c623cb4a661d0f93c619f694e6191f3db6182b3c260ad05a6609f6c7560735de9605ff2045fd1a99a5fb896d85fb3a7575fa753125f998c975f67b1d75ef644965ee19db25ecfbadf5ec7a4d25e5d21a95e5c0f455e3845535e35b64c5dc19b485db0e01c5d7620835d34ff4e5cf003d75c90691e5c7caa315c29e6995c0383a85ba5baf55b9ca3b25b8b3fa65b7078ad5b27d8b45afc31e75ac0c1215ab1e7065a5be0b35a3c92535a35e0b25a1d63775a1d4be159b7881c5993bcef598493595978c07f59691df5594dc4d159434aa0591ead3058fdc5fa58ec2f0e58c6b95f58b6651658ae8f4958a5ee71588cb55b581f25015805e07c57e5980457d3a47d5786fb21577b891b57682f08572d43a15718be9256cdc9cd56cb659056bc2a7356a5cb5656a2f3e8569aec9f567d816c562ab5475616ef1755e60e4e55cf668f55a0a8cb559774b755457dd35483087b5417438b53e73d6c53e1a5aa53cc33a953c2cde853a89ee3537e1e1d5379b3295376ab395360d6495334b7dc532c6f4a530f52a752eca7c85210bdce51f1bd3f51a0bfbb519e871f517bbeb251648aa9514b913350fdd87e50f4233f50be2cbe50bbe52150a6c1c650933879508a3d1d50633472504860d75035c13350120c27500670924ffa8f824fc47f7d4f765c634f486fe94ee96a694ec665dc4e74ed934dd5519d4dd0f8bd4d7b1e1e4d3c58ba4d1dd6184ccd91f14c911b7f4c3ab8374c0ac0194be458af4bcc6c554bc17ef64bbd0eaa4b64eac14afdaf6f4a83a2ac4a783a104a6459594a3e0fec4a33004e49ec6a8549e1726f49bdbae049841319492b891f48cfaf324899fc8f4892e9a3488aca27485ac24947dcca1447bc877f47840eff4733d88246db8f5a468da786461f261c460dc45145e4126b45cccb4145afd940458fb07b457a02254563458144a5c42243ddbea043cca03343ada47e43a92246438ce9fd4338a81d4331a8e943148c4742f7689742f456cb42e04d8142cceb8e42a16fd842563052422b431a421126b241dc1fd141c7935841747905415b1eea413a640f4105225a40f3c2c940e96e25403db9c9403588413fbbeed13f89bf7c3f815fdc3f7449493f3eb82b3ed137513eb9bc333eb910e53eb44e5f3e8c98f13e7f95ff3e2ac2fb3e1f48933df8a9c53da6c7b13d441d903d3050e33ce3aa3a3cdbc7303cccdeeb3cc493743cb8537c3caa96963c2e3ef93bf91c133bd894c73b9e09443b3121783b200eb33b17b3613b0f87653b0d87013aac156d3aa65b213aa3aa5c3a641a943a327a673a2419b03a0b95f839e4d24339a68a56392238ef3919a97838e337fc38dc38c838c6ec94389c7ceb38885dae3882917f382d058c38271b1e37e2015e37df811737b9969c3765aa953744fc70371ebc14370ef1e036fb168836d7f6b936aad6ed369e52a83642ad4e3619d92035e0182035c86d7335c42b433588d4de35667eb035516e38353203ef3525ae7b352432f2351bd0f734f4877934d2cf853494320834816fd83476765e3466c40d343728d0341e328a3411b0643401c22833f2d5a233cc7d2c33b26ec4337f152a333a0f23331e891b327046343255267531fc6c0d31bcb9d131b7cf9031999a8c3180d013313559af312a4f403127314d30ba174430b0ac16308a75e9307dbdc43054f1f33031ecbd2ff3b04d2fad103d2f9cfad52f6c99502f6c48142f463e252f28d62c2f09a2342ecfd47c2eccc8ce2e4c2f722df9da252dc942d32d5336d72d120d112ceaf9572ce882cc2cd46dd72c77855c2c4c0f022c2c9e842c0392ee2b39237c2b2878a82b1ce3a62a88a72d2a21063d2a1b187429cbab5929bfeb31299452a22973343828f56c5128f2caec28ef919c288fdea7287d1da627dca8d927bbd77227b01628275956a1273fea9826e2bfcb26bef9c726aa71b02666f2f92639fe6e26314b2726106d1d25fe19ff25def5c625a26a6c258b96ed256dc1542555a0332529f96625219f2a24dac28b24cabaa824b031e9248dc56d2489a832246b9c26241a771e24170efc23b97cd12373dd402373d2b22353630d234db293232b8d7922e42c9522a93fda22a4d768224ad2a8223697842233a7fb2231d9ac21dfda8f216e924d21690e0d212da96120f4dfdc20efc02e20ebf8d720c97cf020b081bf209be03c2080a542205bda9b20183b42200f515e1ff67fa61fc11d1f1fabff861fa48e961f1df12b1efc173d1ea61c611e95cdb61e88585b1e83858e1e7b7c3e1e7b16be1e6011b31e39665e1ded359e1deaeafd1d9c3e361d859d211ce0cd7b1cb5bd151c54d9f21c1182d81c04dc361bf7180d1be5213f1be129ca1bb17ae71b6f42681b51620a1b3626cc1b309ada1b06370a1ae8ad4e1a924a331a90fbf11a83ab281a62b4751a3cf5ce1a3438111a19ef7119e72bd4199d18d5197a778319553fdd1941ca161941b1eb18a6951b18969bf2181e4b4b1807513c17fc857817e1276317abb78e17a362f2179ddec5178a792b17810efc173aa8ab1720429416bae02a16a7c61e1675d2741617a51715d60f9a158fb82b156bcb2f1569afad155c90c8154ad4eb1520e07415025d3c14f8790914d056d71492d5cb1450ac40144ef51a141fd23d141ee04c13aab33c1314b91a12487b2b1218c6bd1189e9be117c682b1119765010fbf1e910f4fa1e10d327d410c4475d10a9bcb20fe9b8840fd8ca630fc4d7c90faec8d80f9b4b060f93d9a40f85fabc0f2088ba0ebae6de0e9445700e88f3340e7dd1c90e7149a30e2425e40dec15cf0dcdafc30d877d680d666f9c0d3dfc520d291c400d05d8330ce7efce0cdb18ee0cb38f4f0c7d26330c5e25a20c4a06730c370fa80c2062530bcb4c510b8a56e00b5b4a400b48eb660b2adec80b218a480b0ef0ce0ad21f680ac19f6a0a634fc00a4873a50a2f18c30a2b858a0a2243060a203bf70a1782490a0dd8f109e9b65009abd23a097e500009754c1a09546180091c0cd908ce799a08ba607008b155ea0892078a085c5bfb084f24ad083cafb6080abc0c08078dc10806877207f648f307cd6a590771e50f07358fe7072efeda0719cb1706faa66a06f4516206d85e150629509706035b470600f13905f1c70c05eba4da05de948505aca0db04d171db04c4081e046bf47a042910d40407b28803fcd6b103b7cdfd03b2c6ab0350006e03494caf031d575d02ea3e3602e88c310286cc3e024f51d7023d0e730201212201f4450501453d3a005cba85000adbcf
  | 7 => 0xffec67b5ffafe20fff9ea97eff925d6fff00df9ffe8e6020fe40382cfe22b63afdabb849fd0444fafcfee9befc7f72f2fc089cb1fbcfbd4cfb779086fb4049cefb1d3b1bfaddba73faae74c7fa78b9fdfa6abe03fa68380bfa5ea974f9ed8ab9f9ca25e5f985e49df8cb6f9ef8c06216f85b51b7f7f98ddcf7e5e0bef7cec8c2f7829b48f7665b60f72e0021f6d754a4f67a8c3bf5b4c958f5a74f66f5a6bd35f5762acff54ae206f53e5e48f4e04bfef4d3a361f47e0e9bf46436cff460c5a5f43c4e99f3f8242cf393ffdaf3927b89f37b9001f36c130bf3556151f3512ac6f33f8c61f316886bf2aa6ed2f1d9be62f1d3fc7ef1bd803cf1633849f14b498df13a4998f1372627f1222065f0ae932fefe427d6efc07eadefb33300ef1adf0deeacb83aed986e28ed7d9951ed5bb066ed3df3edece5a17eeca0f297ec8f286dec645efeec015ba4eb7677baeb711416eb3d45f1ea258974e9ead25ae9e5b81ee9e0f47be9992cf3e97c3c43e96ec58ae91a2a63e8ae654ae7ebc6fae7db503de7461c45e73d66b9e6e4d977e6d5e782e68851c8e655cd8ae648e121e5cc41fce5ba86bfe4b08caae46efbc4e44776ede4116742e3e8b599e38de60be38c5a96e387d85ee36daacfe35cf26ae328aad6e2f82f62e2d30ce3e24e3246e239b84ce20eeedde1efdccae1d8948de1a275b8e138a840e107e158e107094fe02307ecdffae688df2a1e2fdf1d6e43deb13626de5e53cdde508940dd800c03dd5d3e58dd446679dd258bb7dcfead64dcf0ac24dcd17f1edc970994db8dc567db855735db686685daef6fe6dadde3e6dac0dadcda6d9059da501d6bda4bdb32da3d5bfad9b85866d964a08ad930af34d8fdadd9d8f85f90d8cfb0ead8c444e8d8a5a2acd89efe29d88ffa6ad88769b8d875a6b4d861c94ad853e315d82f53edd800fae6d7968d3bd7967510d67c7dcfd663aa00d66207a5d6007ab3d5a6135cd5a208d9d57ec517d57a104dd570fb3bd4fc8943d476a6c4d402beb1d3fb191fd3a6031dd39f9810d37b8745d2483c1cd21d08a2d1f9918cd1f0f22dd162cf85d112f664d1090558d0f66218d0e553dbd0bde062d0a4ee5ed09d6068d08c0cb6d033a80bd019bb5ecfe82ee5cfe7ebd9cfe572d8cf6c3645cf0111f4ced5989aceb60eb8ce967e63ce0c5929cdfef477cdf8f1e0cdd8903dcda7f8ebcd8dfa09cd8757a7cd0faa03ccfd501dccee4376cce90895ccba7201cc95453acc805c25cc59ba9bcc520062cc03d623cbd78d7dcbca6725cbb89dd7cac5f578cab60155cab06f2aca9f34ecca9ec998ca6fec28c9fdda1ac9b00d65c9ad4e90c98df45cc8d744abc8ca4cfcc8629c16c826e5b4c817fd41c7fb455ac7bb0e70c7ae3253c7923d9ec7708fccc72c5f63c6c175e3c69172dbc66916f1c5927bb8c5812084c57fb43cc5537d88c552b133c5529f24c549b692c51b3e7fc50705b5c4fbec7bc4cd8369c496e864c46350efc43357aac4120a51c3efa181c37c8636c3529358c35288cac349e8d0c33889e8c318f304c300d246c2fa7501c2d8e3dec287f5f2c26b5acdc2396045c2365c2ac22a57a1c1c42997c1c3d308c08bd505c0602e5bc0439319bfbdf98dbf79bb8cbf5fceaabf58c1f4befca743bedacd55bec07975be8f6a12be3e2aa4be0cd421bdd17593bdc9a115bdc4a3f9bdc2cdf6bc8d8fe9bc13a6d0bbb22535bba3da7bbb6eb6abbb681117bb301822bb0f5602bb0f3dd7baaf1e40ba80ba30ba1163deb9d4069ab9abe25eb9a6c514b979437ab948d212b929827bb926005eb8f3a12fb8ee8c84b8ee7459b8ca027ab875520ab813430eb7e3f024b7d941b9b78de9d1b75879fcb71860d7b70be167b70065d8b6cd0502b6bcefecb6ba337db6790d79b654888cb5d4530db5c53ccbb4f79759b4ec5ea2b4d72f21b3c2b07ab3bc3d00b3b21afeb393a481b390eabeb35f88c8b35de162b349f417b1c5892bb1b36372b18f1210b173e3c4b1292a99b119468ab0ea870fb0daa801b08872cab0670c3db061d15cb056405ab00fc7f5aed0903daea83c28ae808686ae7410bfae67a94cae630899ae4642bfae4107deae17925fad953d90ad5bc6e9ad543b59ad3879b0ad28d62cacfb4bc0acbf4a1caca86581ac94c9feabf6c8e1abdb64ddabb58cd0ab690cf8ab26d0cfab080caeaa941594aa6e61d8aa41ad63aa28e917aa0a3ba2a9ba9b5fa9b2bc59a90c479da8e29829a8a91a2ea87e50bfa85191eba81b4d65a7e97224a7b70202a7ac2071a7aa9b9da799634ea71986aba69af5bda62e08d9a5962e04a58b56f3a5783abea552d297a46b2379a3600e06a345e61ea33fcd6fa2b89ab7a28f90c9a1930f37a15b7e73a00a0abe9fdf7d789fd378f69faa265e9f5d4c389f44862e9f2a50c29f036da79e8d28089e4e82779e3f00949e3e26699e32d2f49e1813519d793f009d5af9509ca652679c55f3129c493e859c492d1b9c4690639bcd48019b821a779b5e5b5f9b471e759b408ab49a911c459a8e49dd9a3a86269a15b3589a12b19f99bbacd399a72fdf999b9dbd98a9ed12986652599865276998632a96985f1073985217d19841908397f7bee697d5c06a97bbc1889782584697642c5c975c1a599752a63497529f909746e488971ed53a96b04f6b966306f096574dbb96445deb96301e6b95d3a8b195b49a9d9591129d952c50329526154394eb9fba94a1f36094a0e2e3947bbb0b946ffc0b94419d30940c6a5793f25e5c93485904931fd44892f6346191ad301491a87f7c91845478910972ce90d6756590a5c2a49096de7090603649905aa790905a155f8f8cf8348f4af9008ecba3aa8e9bee7f8e6d19978de6c9718ddb5d278dd4d2248d93757a8cca93368cb5bd718c6727c48c5adf4a8c503a528c01dd9a8b7e38908ad52bd28ac5efae8a1a8bea89c1eaac89a7ebca8903a03688d463c2885502de87e8bfa08772f83c87530f5b86f3898d86c65bc08649abca8604e5a385dfecb4859c7e2a855ddfa184991048846fbe83846846ba8427589584221db483de51f883cd828d83a6ca72837e914c8353c7dd8324c66a82f7c9f982e10b0182bd4ef582a31989829fca72828308b2820ccba981bbb1508186992f8114f25380eb85ef80ea9ab380c9435580c92b2a809e61bb809c8577808a36368082500b807fbbb1802bfc127fbea3067f9bb1357f8df3ed7f564b9a7f3330cd7eff968b7efdc1a07eb6a6ff7e5352067e2f3f5d7d2b60727d1acb847cd24e2a7c6e28df7c6a156a7c5ef3537c32a9537bda6bb07bd7d93a7bba61797b3052327a9ec43a7a8eba6d79dd765979b70fbc799ed8b47929212b791332e87909db647903e16a78482f777819abaa781096827806110f77c3050f77b457d777ae58527788a86c774a09e376e911e676b6b5f9769e96d67673d3347673bb0976675d6e7642601d7638af5f7620f990761bbeaf76014af275f8e22c753ff21f74ddc0ac74ca670d74c635977456b09673d9cf3c73d3705773d2de2673d17fb273a7db92736cd01a7363fb41733af57e73105fa872e2c37f72b5e2bb72a24634727cde09721b8d7071dfe86471c1985f71b2a6d971b214a871ac9dfb71955230718a02c47089f967705d26117032cc34702d68776fd289706fc428f56fa686036fa6023d6f680f526f2ded516f21b8196f072a536ebf90896eae71496e98cf926e6eb56c6e408cf46dfc72516dc99fae6db1b9986da310326d660dc46d1bc1a26ce662366c54e3106beceffc6bcb896f6bc64e8e6b50b8926ac8ce0a6aa508066a8309366a429d966a37d23d6a1f8e6f6a10cc5369af2f516995d68b697c0f91688d535e68623fb86811d90f67eb109767e75af067c79550679ae67b6773b11b675b73e46753ff6d67464b54673fe20f673ca695670d12c566cac74166a26a8f664e15f76642dad86630dbda65f1539665f10f9165cb2b2f65c5e8ce657a1cfd656eb8d46563c754652581d664fc89ea6423e3ec63d4179563c48d5e63bdffd86384c25463800639631267ce63109da36303ff6a62ecd79062e6d17d62e2257c62b0ff35624595c861eeda9461d0f93c6145f9286136b44f60e4cfc960de16ea6063a62a600170305ffe476d5f7bb1945f6773975f332a405f2d56615ed28c785e9dc38a5e630ec25e1f14bc5d563f205d48a11d5d1260c25d04ee765c923ee25c8b890d5c7caa315c73b1225c657ee65c34f3e45c23fc7f5b895f495b7824d55b3575a25afc31e75a5be0b359c657aa59b1782659948776596895cb58f7919c58f182ce58b6651658a58e6658536f7c5838652358140f2c5805e07c5790aea85773bdf8560c4c845513085b5510d8415502f35154f3a723545a7dc653e6bc6453c9a49b53a6313e538ebf7752ca412c52c8c89351ed9a7251d776b4518567c05163c5d3515c656c51595ef6508b34c35089edcc506334725058dc4c5007c262500670924fdfec234f61b4804ec981594dac58cb4d9857364d18b6154ca8b7db4ca797bd4c5936e74bb460ae4b8add194b6d83414b2325804af70ad44af6f2a94ab294694a85db8c4a63ef3c499542bc4960f84c490b230448dc901b48c4c5fe48773c4848735872486539244865120e485d06dc480793834806fd254800f43347dfe81f47a90f824756027047407e4b47271a54470015a946ef1d9346bbc69d461b55dc46036c2b45be5e8f44fffe1b44c8b40044bc81ec4465b813440d6024439d9511439b69c4435c72584354e3f94338a81d4331a8e9431d567642ccc7fb42a1cc614259d62f421eb7f942136d624191c68d415e661d412a750040f3c2c940c4ab284070279c404ec10f4049862e403588414002da263ff43d8a3fbbeed13f98830d3f79bcb73ecd203b3ec3c8b73e8c98f13e21cc273e1366303e0ba00e3e0796bb3dff47313dd398fd3da08af03d994e093d71370b3d5a2a6b3d441d903d108afe3ce335163ce31ceb3cd3cc163cccdeeb3caa96963c912f693c6a4b953bd962053bb7ca433ba476363b4d228e3b0697ac3ab6c7543aa68eed3aa3aa5c3a4982173a49311e39f1f07439e4bc3039c273db398d5daa398ccb7939766076393d0e57392238ef391de89438ec3feb38641cdf3805f22b37f381e037de327037cea49937c8b16237c567813793d543373c566c3704861b363a163435b4883b34706515346e58963462213833f4eec033c844b3337e28dc32d09152325c51de323aeb513235b070319dc2a831893b63310aa5e530511ecc303cf689301e79bc30077d072ff4dcbe2feb71732fb5d4f22fb51ccd2f988e072f39274c2f37ed892f375b582f339d892f2f13352efcb5402e6c5b802e0efbc52dcbc6622dc942d32daf43f12d909d432d63a77c2d54d3ce2d0038a72ce936782c956e2b2c84b4942bde1ab62b805c4a2ae1201829979d38297fff8529692728295f92cc29527f1029306f52287bfe43284cdc3b284216fc27a6f9c826d53b1f26cab4d426b535c426aa71b026a80d8e267579e72666f2f92662bb632654551b262abe142604290425e7866825c542b5258b96ed2544aea724ed179324cfec8924cabaa824b471a124aacba1249416cf2489a832247542d6245b43f4241ca92a23e552f323a6da31237656412358cb3723102c7322ff63ad22abcc8122aac8862293c6572236978421c7248a218c2ef72158a38e21434c9c2080a542205bf8cd2038ecc71fcb1d851fb34b221f9796e71f6b65791f4e74c91ea61c611e4fd7ef1e47c7691e1be5ac1de442c11d3660dc1c5a18cc1b51620a1b1b01c81acac5941a97a7721a39067d19f459ae19db41c619601e9119371c3d1906aa3018d9163f18d4d2b818babc5218969bf21876020e18693f4f18321aab18072eec17e1276317cb85ac17aacce117345b5c1707417e16eddc7b1675d27415f8300115f6f9aa15ae79371587d68f1572b938154cdf53154ba9e31515f55814f904a814e81d4d14b9fdc814836eac145e1593142e00ed138dafb91352448912b2db5b12a7dbfc12a503c712a134de128ace5b1287b8471262a52e123c009611fd620d11a55d0810bd29911087127e10825d47103fc8df100ca4f70ff34a490fd1ecd00f8ab3480f2dc59a0f0aae700f0305660ecc9d2c0e967d6e0e7f6d140e5b33bc0d3dfc520d10626f0cfa6b9e0c21b4230bbf8e0c0b784be20b607ddb0ad21f680a75636d0a5e34a90a55d9970a2dfe8b0a042bd409772f6c08fcd46808f1903608ce799a0884bb0f080d350d0801607c07ee0b9d07d40cbb07ac91d806f45162062ced260603478f05ea58be05e656df05cd421f05b3433d05a6617605450d07050333bd04d34a7a04912e090476f89d0462877b04410d4d03c7fdfe03bb252903ba92f8036ce708034ad20903090bea02ea3e360286cc3e0265cc39022438e8021b110201bbcb860122dbc100f6330200af29a3004c2ee8004224ae003c4c0b003a31d1
  | 8 => 0xf13a4998ec8f286dec645efee7461c45de508940db686685da3d5bfad861c94acfe7ebd9cda7f8ebcd8dfa09c66916f1c2396045bb6eb6abbb301822b926005eb78de9d1ad953d90aa28e917a8e29829a2b89ab7a00a0abe96b04f6b95d3a8b1946ffc0b8ad52bd2837e914c8186992f80c9435580c92b2a7f3330cd7e2f3f5d7cd24e2a7903e16a7642601d7620f990761bbeaf73d17fb272e2c37f719552306fc428f56d660dc45e1f14bc5c7caa315a5be0b348773c48485d06dc4191c68d3ec3c8b73dd398fd398d5daa398ccb79303cf6892dcbc6622d54d3ce2d0038a724ed179323102c732236978421434c9c1f6b65791f4e74c919601e9117e1276314836eac13524489103fc8df0e967d6e0b784be2022438e8
  | 9 => 0x22369784
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0x4341000002341
  | 4 => 0x6435300008123000004d34300001334000000e34000004b22300005333400003622000000b2520000022510000ab22100002f3240000753040000043310000093240000073230000033230000023240000ca2200000b93510000723310000502100000c525000001a3140000a125000006e3310000cc334
  | 5 => 0x1a63250000bc26000023432000020230300020a3510002f031000009133100018e3320000a53510002432120000d93510001f63510000d6342000148341000005b2300029026100019922300004032000023c33000017f3140001cb3600000faa540001d83510000e3a540003343140001bb3150001be35300031023200025626100023326000001e23000026d32100028b3210001cb3500000c236100000d31500031031500009e30200002b2600003043230000fab430000033020002693400000e3b4300017536200027131400002a35000001f302000069a2400023b34000014435100000b35000008f2150000a335200013532100013235100029d232000069a0100012d3610001473210000882040001253210001223210002a631400029e33400010e3040001a72040000aa3300002843350002003400002173140000f835100002e34000035231200007024000004631300003a3400000ec3020000e37200002af3600002b63500003e93040000243410000bf3630001033120000f0220000484b130000d0b4000022f3340003c123000009f3610000f73310001723300004b230200001632100007932100007335300007234100003d3500000f826000006c3120000673410001763140000573310003f62140000cc21400003735100049a2600002a735000002134200012e35000055834000001436300001e3210000083510004b33150000b4331000145301000274221000051330000180313000000a210001a7203000000b400001623130000b73140002fd3050002f63150000ea33100013b32400013a33400018c31300012f32400016b35000011c3340003e43310002b221500010933400041b35000017735000010132300004822300042e31400004e3140000093210000963010000482130000162340002f63610003833010000a53410000c83240000c63340000c33340000faa530000b33350000b133400004321400002f301000069a530000d730400008c3350000c435000004630100007a325000016315000176321000005a5200005833400004532400004034500002c3230000273410000153450001483030001c32300002dda5000000532300008820500024b3610003ac33000038d34100044b3130000432320001c43200000d07340002b9b320000a73210004063630000e36250003f73540004d13210000363120002d43520003e3351000090215000069b410002e93410003ca3530003af31500009a325000005a400000943300003987310003a536300039435300027934200017c2310002b9a420001a72050002623030001153600003763400001d03600000d33400004013130002f3331000005a530000df32400004a32400000073400021c2600001fa32100035435200000e3320000b43350003393510001a7221000016332000323353000464b030000a63020001893400000d0a500000a331200030734300025734100012f2160002723510001153500000df3620000043310002f23620000b03500003323200000bb31200030831400027b3120002d235100039d3400001e3a430002db3230000582200002c633100000572300008f2320002ae35100026424100029735100004c3300002863520000882030002853640002123610000592210000faa03000484a400001e3b320000e3b140001082140000e3a0300025e3420000a33240002563430002ac2100000b3221000000a500000c631200019535200023e36400023b323000005000000233351000396314000000000
  | 6 => 0x12931200020c2120003382060000d830500013a3400002b832100000d3700000a9203000116350000131b4200039c20400013d350000236320000028b13000395221000131b1400005520500007ab310002a632100025d32400007b3010001fa212000021b140002c93340002f02210003122120000d32430000963040001e8305000089b500002d220400000922100024c3260001b63400003c83400000162250000d53400002982320001ee36000026932100000cb010002b932400007230400000bb510002742070002ac3350002ae370000062b2100039c2030000feb4300017536400025a32500029123200010f3150000e93210000bc33000006e22100012d2050000aa7060002c820400042a3400001a03300002aba0300024c32500020b32100004931200012f33000044e2030002242300000e93500001e9b040000fd2300000b237100015c30100006a204000197350000332a63000275340000323b4000012a20300004f22600040f33000018f3300002da32100043b31200039e2030002f135000010c23000010b2300002fe20500009fa640003327450000a136000018933000031eb500002afa230002aba620002dd3700000c42050000bb2210000f53040002242210003983500001ee350000086350000001100000203a500000ec3500001ea2030000adb02000109a6000029ea6400014c363000031b13000089a64000249a6200001810000013822100013c3520003f322000019f20400018a21200025eb0300001d3300001d62230001eda6000022a313000205352000243b030001373620000663050001343610003102070000e61010002bc232000289a530001267400002173430001f0205000367306000335730000104305000192351000077360000130b0300031732300006da61000297b2100001622600009d2140003df204000068a530000a3b5300011b3610001d62030001b222300011837400009fb43000115364000062a510000b23160002e9a6100010f36200041e20600013620600022f34000030633200044f3500002e97340000153020000692030001e03430000bc31200027e35000026ea630002742050000ff3630000fe3510003772400000a130500020530100014e20400016a214000089b430002393350000783400003cbb400003712040001d52030001e435000006e220000081b0100007b33200023332400000322100047c2040000e932400018522500014b3040001efa6200000f3020001a82040001f53400000ba30400034334000008632000019d32500000732000022832400003e3200002cea620001223130001562130000e43510000e23610001efb530001c43210003983600000de3010000e0374000243a630000f03600000df3510000001000000362030003e2a6000015f341000136205000075332000068b320000092030000e93400000d8363000028a540000773050001d33300001f32040000ce3510000cd3610002afa610002612140000ca230000021a250001a93400001fc3240000563400000603320000c33210000bd3010000cf2050004383120002ab7450001793210001b230500012c2120001022200000287200003bcb030001503600001e03200001ee370000297a6300009c30200000ca5400000ba6300035d304000246a600001e33150002452210002c03400002977420000062520000b237200024234000032520400042a3500001dc31400020b30400003434300002834000036ca6000003f340000289a640000ae3620000e22120003cbb530003ef2050000a02100000a5342000203a510000023700000f03700001b52320001fd3600000a1361000096210000478a500000c6a610002257200001eb20500001f35000001d35000006d7120000ec33000009533100002d35200009235300000ca520000842210001bd3340000903520000ad30200008f35300019b32100007c30400029821400021231300009bb050001e9a1300008821000015520500001d3310003593600001b2315000021b530000572020002912140002e52040002753500000a63050003db2050000a92200001dfa130001973400001ac2240002ea3040000adb040003f1a6000000e3600000e030400015e3430001ce3400000c6b4100000cb4300026e7510001e322100009bb0400010622600007736100024a26000021522500013b22000017120700007c32100014036200005130200018e31200006e3310000fd22600017532100024fa63000081b21000165a620000683410002703210000663310002ea3600001dfb030000653510003a620400009a2210000633610001aea230001a03240001863120000ef21500043aa6500036321300024c3430001aaa1200013832400005a3210000593530000ad7020000b52210001983240002437450000222100001c434300005121000047520500002f3010002912170001f620400002424000002c3500000483510001613320000ff304000230a2300012432400025c3300000b020400043720500019e23000014c2070001433700001a636200004e33200016f3130000e022300003e3630002bc21500033820300023075600016c3350000932210001ee34000015d23200015820600011530500000ba6000003936000012831300036d31400016a334000119b400002b120300014a243000184a6200019621200017fa23000331b410002a5225000126a620004073300001aab020000f03400000f23520000287400000cd2300003c83300001133210000323500000fb32400009430400002d3610000c420600015c33200021f20500018ca6100046f303000203a620001efb400003272320000da3150002d22060000ea3240000f03500004313400004043620001712050000c6a500003e9a600002037340000d830400040236100040e3300003fab0300002035300001e35100014b3140000153010001463120003317130003102060001e9a240001b82030000e531400030535000014034300043d204000014321000013361000007340000165a5300000d3050001ed7510001ab23200027230400003c3010000bb23000000d371000331a6100012c20500007aa510002273260001dfa240001723520000063510000ea30400012f3130000e03210002093500001df7560001a63520001352240000feb5100000d32100041e20500000320400034a204000067360000038a0300038cb0300012632300009b7300001dc305000131b1200014c2050000043210003c13300003d2a5400041c2050003043600000ec34000011633400015f35100011531500024fa020001872310003a22240001103130000df30100037a20400002422100018f2260002af70500033a20400010732400046134000019520500007d2040001aaa6300024b34200001c2210001503300001872260000fd31500034be120000712210001aa74500029633200020933000034834000024a2400000f53140000f234300000cb4100006421200007aa500001a630200010f31400023b3300000b52020002ad35000000ba010001e73210001d8325000121a620001b031200004527000006735000015121300034335000038d71400030321200006da600001ba3420001723420001b521400013e2250000252140000e232400010ea13000280a6000034bf510000a3a050000753010000df313000062a500002ad3300003983700001a73600001f020400017b20300003a3320001043600002b332100009ba6300038b2520000fea630001cc3120002dd36000016e35200024235000043e2060001322030000c034000030e3400001343040000fd2250000f330400018c7150000b33430001dc3600000603010001282150002d920400000821200012d2040003a62060000c333500028334000040e3400002152260001b232100015035000004d3040000be314000147340000368206000020270000143306000168a630002693300000e83040003c52040000ba3140000b73410001663310001cc30400007d203000297b230001663120000b43140001b52170002e52060001022430000db360000031b6100024e2200000563210000fd22100040030400009fb1000000c32100012a2050001e43040000a632400008f34000004d3030001b521500011632100009e335000289b240000a031300009b33500021523000020b370000062a6300009631400019120400009431400034a2600000092050000d533000038db150000b231400001322000003f32100043b32000011123200010d2250000be2120002d633000014932100008831300047f30400037c3420000863120001e436000007ab4100005a30100003d2200001112150000be20200040636000001532400047520400016b20300015d2140001683030000d02140000ada140003ff30200002f2210000aaa130001cd2050002363120000fa221000320a5300007120500026bb5300019833100009ba14000126a630000bf2140001aeb0400011ea6300007431400014d2030002d1205000005310000119a6300025eb5400000e3050003632040002ba20500013071500011e7450000442210001fd304000025331000016220000089a63000108a61000067370000062334000119751000368204000126a5000011532100047e204000274204000345352000081a5100010e7560001d1205000077304000109745000057334000108745000341352000021a610002dd35000046a2040001dc3700001962040000533450000f4a630000ca2240000513120000fe75100002630200023920400015d21700011a3300001393300004063700002e520500038830400026bb5100009d2320000f47240000a3a0100000234000004632400041e20400004533400017fb500000e832100018c7140000c42070001793400001a53500002f13210004813300003543300000d83210001182050002392070002ae35000015d21600003930400003233000011d30200004e3010001ec214000158205000031a6000000d210000320b320001f820600045e35000034a20500043d20500034bf1200013436000039f2060000e53050000ea302000006202000259b0400020b3600003102050000ea31200027820300039020400002b31500001624300002632100004632000002431500047e20700036ca010001a7304000271b120001a63430000e4342000109b510000da22100022d3210002f13400000c031200003430200001f32400002031400001c32500001b33500001c31400008a2210000db34000020b350000017324000168a6000010525000000f31200000d3150001923320001b100000008a2050000d133000000a3140000c6620000161302000031a630001512250001712060000aaa240000033310001182060000ec3700000a3a240003582040003b7a6100018c6130002473400003483700002ea370000165a5100009ba650000e23050003483500002d12040000ea330000126b40000021a230000a376100020934000005720300009f7510001503400000043100003c922100040831400010f3320001b32320000293020000632210001fd370000054210000067340000165b6100000320100006d70200035a2200002da30400002223200000ca530000e536000036320500020936000017b2500001267230002ea3210000ce3210001dc304000081a630001307140000473010002d43210000897150000632050003d320300000920400014c22100029a2600002d12060001aab5300001721200014c20600040634000001e2120000817420003e5a600000953300002fc36000039f2040002c7340000108b300001712040002dd340000335b5000033a25000005f22100020a21200034836000040635000016571300015f3320002b635200031433000031b3540001022250003faa600000532210000b933100017334000004e36100018cb420001422040003f93410002cc3050000102430003153520000053210001fa20400039c20600047e2050000adb62000137221000062a6400018cb530002a035200047320400005d210000238205000332b010001f134000002630100010622000045436000020122100039f20500015220300022e22100009c3320004573400000a9204000349350000200221000132204000259a6400018c72300007233100011b21200037a20500025736100014c20400000cb210001ba3520001e97600001bf75000027420600003d221000207a2100018ca62000249a540000753410000f3370000246a6400019d2050002f3b1300014e2130002ae3600003ca36000003c332000130613000317321000038a620000da20500034bf500000b233200004c35000005a221000060351000131a030000353310001a730500023637200003874500038e30400036820700004f2240001d832100030a340000271b320000a1321000122232000028a6300003174500040d31400006db5200005d304000249a5100026bb410002d83630003a922100002934300010430400015d2150001656140000043700003a0a1400001f313000081a4100016334000001921000004932000009920200012f3400002cc32100035a2210003df203000259b43000424a5100000c72100008a203000121a13000028a500000e53700000b23150001522040000bc32000000ca6100009b73500009d21500000ba210000353210000153310000f92100003a12040003a6207000249b430002c52050002497130002b534100016922400000c72000039834000000b7450000073210000a130400025731500023734300039c20500034be4000013620400035d3050000e7301000076212000077321000130b530000e33020001eda24000310204000249a610002ae3400001322050002c520300004f22700018d20300026633000023735200013620700008033000001f232000004303000403340000126b230002597120003a4204000121b5300027173100016870300018d22100011eb5300002c34000019120300016c321000231350000031b510001062430001dea530001b32140004173050000eb2300000e13120000632040003673040002363260002392210000ae22100010eb6000022d3300003bca600004313500001043210002a3304000108b510001f82040000143050003003030002883310004632200000f4b2100007ab2100027235000034be0100029220600016c3040000ef2320003abb510000f33600000d621500016f3030003e5a53000031a410003e2a5100032f3600001656130001433040000627340000f4b430002496140000353300000bb3010002437100001433050000572050002783640004372040002be2040001ac2620003673700003373600000f33500000572120000a73210001edb4300024961200023e20300001622700015934100026e35100026c212000280b500001a036200019521200029a20400046f3500001ce3600002c421400033c3400001e03520003c92300000162210001deb320000ad0000000aa00000033c32100026bb13000028b400002b633000003234000019032100000d320000259352000104370000130b0200024737000025736200009f0000001e437000037832000009b0000003563400001d335200024735000016e3120003743140000c6b23000002350000207a410000e5304000184a630002f331300014832100035134000000231000017fa240003c13600001bfb420003a620500025a32000017c330000062a2000024fb13000021a030002ac2040003983210000232040000890000001182030000f4a500003c520300000bb300002e832400034b100000393a520001ba33100035d31400008100000036530400023637300041e20700038ca2300001b20400021522100020234000017625100011d3120003a420600012d20300034b5000003493300002922040000aab640002b433200022f36300014222000022e36200020c2050001fb20500006b301000077370000379a520001a731200017fa2100003d230000168a54000297a500001fd30500024736000009bb3500024fb1200000ca510001a233200004c3300002d632400021f36400021e36400003620400005f30100023920600006a212000230b40000013222000207b510000ec3600001a53400001a03250001f220400004933000033433200017a3400002113530000533010000543210002ea35000015820400006e23000019832600042330300002622100005b21500029220500032b314000184b32000259b03000081b230002e9a5000017fb430001343050002ee3040003f17210003673050000eb2210002e73050001ef35300017a32100007ab420003e574200032f3040003b434000006db410000b73400003d620300013b2620001317510002423300001422030001b82120002e63400001e33240001e13640003113140002883040003692040003fb220000106225000335a61000332a21000131a6400002e30100013d3400001aeb0300013931200023920500047e206000168b420004343030001d6314000002360000062b340000fd2240003003130001d5364000081a500002b232400009ba2400019c2040000310000000cd2210001142430000c42040003072120002f93140000ff305000243b500002a13520001ca34200011ea2100034a2700000a3a030000ef21400034a203000168b0300001d210000119a2400015e362000031b030002322430002382120001bd3510000627140001552040000b4340000323b2000006da3100004f22500002022100033733000010f3610000adb24000021000000108a2300043e20400015820700044720400009a3130002e52070001b2364000062a610000fea640002db2320003682050002262130001532040000b73210002a23300001a73610000f4a5100021423200031a22100000c000000038b5200000b0000000642050001263400001a036300034520500037726000006034100026b313
  | 7 => 0x16321000024e5300000570300001da70000018705000019e5100001f705000043f50000016b4100001672100001634000001af15000023603000000703000012706000016b7000000a621000015b3100000022100000f605000011a52000025b30000019f61000014b53000033706000021b51000013705000036730000032b21000010a64000028605000000b6400000fa63000006e0200000ea63000024e64000003a5000001af52000013b32000012b4300001ae32000018604000009a70000007a70000005b03000041f40000010a60000027a05000040a40000041f30000019f12000016a70000007b5000001a106000019e4200000fb4000001c721000024f2000000d70400001610000001a40500002535000000d76000001910500000be5100002da04000006f60000010a6200000db70000003b6000001940100000da7500000d360000021b60000021a6100000070500000ca6400002e704000024e4300000060200000ba52000040a5000001860600000aa25000024f6300002b320000019e03000010b43000015a50000009a65000008a6300000fb3100000eb31000017b0400002f35000001ae4500000060100002bb2000003da61000015a30000019f6000003b202000034b70000015b7000000962100001270400001ae64000000606000013b7000002db61000007a74000034705000045b4000003b602000045b5000001ae5300002ba30000010b40000009a62000006405000006a5300001d603000017b03000024e32000016a60000019e1400000db5300000c60300000db0500000cb43000000605000005a7400000f60200000bb20000004a5300000ab5300000d30500002532100001af42000006404000039604000017721000011702000009b53000008b30000034304000009723000032b70000003a6300001ae14000024501000003602000019e5000001c303000027a70000031a7000001ba40000032340000002a7400000f70300002f33000000d72100002060400003bb40000004500000024102000009a72000020705000021b21000024f1300001c70300002331300002c100000024f12000001a6400003b705000001250000007b4200002210200002440300003eb40000003b50000006b32000000203000024e52000023713000007a2000003070600002060300003bb70000007a30000006f32000037b3000001ae5200001e102000000603000029605000005b4300000534000001cb6000001ae43000013a6000000bf4100001d323000004b31000043f40000019e1200001af13000029a70000006504000013a70000009625000015b3000000bf4200000b50200001c313000023a6300001d723000022a5100002161000001f704000019f6400003eb70000003b31000000a2500003ab6000002722100001af6000001c100000013a40000001b60000002b4200001c713000020a73000043e5000001bb6000001fa71000006f0200003ba70000023221000021b5000001ea51000009704000010a5000001ca5000000d361000027204000001b42000031a6000001110500001860500001da6300000be5400000640000003070500001e10400001b32100004510000001210000003eb50000005a41000000a21000016b21000039a04000025b6000001d22100001ca73000003b3000000e106000039607000010b41000006f1300001470500000650300002b740000023100000019e4300000574000001730400001b721000002706000034100000000b7000000da6000003ba6000000c604000038a50000010b6000000062100003470300000fa7000001910000003272100000a605000001650000022a02000000b53000027606000006f4000002bb4000001a50600003ea20000019500000006e51000017303000019505000008b50000043e13000008a3000001af6200001af6300000634100000d10000002ba5000001ae5000001910300003b702000005b71000025b7000002fa4000000b105000016a51000019f52000019f5400001770300001a403000024e20000006f61000001704000001100000019f53000005a6100001470300001f203000025b50000043f10000029204000024b30000019404000029606000045703000019e1300001ba7100000c70400002bb3000000db60000007b20000000a03000021b40000024f60000038a7000001aa6200000960400001bb2100000c221000042a64000019a52000006f1200003c100000006e3200001af4300001a10500001ae62000041e3000000ca7000000610500003ea7000001370300002cb70000009725000009b70000001351000019e5200001af1400000be34000014321000041e5200000640100001af1200002fb5000002eb03000013605000025a60000009b7200001a10300001bb5000001360300003a760000019f6200002360400001260600000410500000be53000005b4100001910400003da6000001460600000be42000041405000017313000003a70000041e40000019f4300002960300001ae13000028703000045b7000001070300001ae6000002c330000017713000019e6400001760400001870300003fa6300004140300002cb30000006e41000008b4000003ea64000009a6000000d603000002605000018a03000006e5400000fb60000006e50000018a13000017a23000014704000006e13000028a03000001b70000030b7000001b10000000f70500002f321000037b4000002060600002d603000021b30000019f02000001b50000024e3000002d605000007b7000002d60700000f70200002f721000001a5000002ba2000003da64000032b60000014b21000027a03000020607000010100000023a7000001ae12000006f42000016a61000006100000010b50000024e60000017b61000017101000040b0100002720500000d60500002ba70000019f0400001c32100002cb40000008a5000003ba4000003fb32000019e62000027a2100000be32000006e64000015a61000025721000016b7100000c605000019a63000014a1300003eb4200000270400003a10000001af40000018a0700003233000002f74000003470400003ba0200003da50000005b70000018a05000032b4000002fb3000003aa25000032b30000013a62000012a73000011101000032350000031605000024500000015730000023a2100003c60300001ae02000038604000009a71000043b03000039a75000006e1200000e10200003db43000006e4300000be21000037b60000006f6300003cb1300003bb12000016a50000041f6000002bb5000003b605000005321000006e4000001370200001ab5000003370300001db72000043b02000038a64000017613000010a63000010b7000000910000001110400000fa6100002762100000ea6100001cb2100000b50500002b214000000205000043f02000028100000018a24000017a74000006a6000003ab5300000db03000035a6400000b101000036710000007b6000000e105000008b6000000bf5200001732100001876700000f60300001775600002cb51000041f02000006b41000011102000005a6000000d30300000bf51000003b4000002d204000027100000039b5300000b40200000ab7200003bb6000000be4100000d70300001d62100000e103000019f5000002fb60000016a7300000da7300004110000002fb4000001770400000ca6300000962300001820300000650500001af5000000561300000ba50000040100000014a2400000aa2300001cb50000034a65000014721000003221000038b41000037b2100001574500001860300000ca21000006f52000006f5300003370500000bf32000009a6300000b104000008a60000012605000014767000036b31000027b6100000ca60000003621000033a25000006403000005101000005b21000002705000035b4200001bb7000001ae40000016b50000017a61000002702000019713000004102000025b21000020a0400001533000002910000001374500001275600003eb3000000b102000017a50000023a6000002eb70000015b60000007a72000034b6000000bf2100002fb70000043e0300001f60500001f70600000a70500001f603000000704000006a52000024e5000003a304000003a6000000a70300002e100000018207000033606000002604000045b60000031a64000005a70000006f43000001313000006e52000005a73000018205000001203000011a61000014605000030a75000004a51000040a70000034b5300000c621000006f64000006f62000011734000005a5100003860300001470600003710000000fa72000007a50000017b7000003ca70000007213000006103000004104000003a6100001af30000038a60000034b04000033b5300003a70300001410000000962400001ea5000000a22100000f74500001db51000002a7200000e745000032b13000009703000003b71000041f50000020100000018a0400000e720000000a05000006e63000032321000030a7100003c60400000a205000004103000001a6200000aa0500002b340000015a6000002bb7000002d60600002fa6400002ea50000017a5100001bb4000003274000001470700000da24000009705000031b41000017b7100001cb70000002602000005b5100000cb7000000d761000010a40000021b70000033b7000000220300002760500002f750000017100000030b5300000aa74000031604000009724000041a50000009302000005b50000009a74000008a7200000a761000016b40000000a23000007330000028a70000001a7000002bb60000040a6000000020400000972100000874500001f10000000170200001ae3000001761400001a100000032b50000001a03000006e62000007a1300000560300002fb4100000a70400002eb1300000160400000775600003ea60000019e0400001510000001da6000002db1300000922100003d10000004060300000674100000773000003910000000561000002ba14000004a6200002f730000005756000018a0600002575000002aa5200003960300002b72000000ab70000029a24000017b2100001db60000003a72000037b7000000fb70000027a2400002ba60000002a0300002cb60000002707000006f5000003960500000374500000be52000024e1200002d100000003a30000003100000000a7000000da7000001a500000016b30000025a6400002cb23000002756000010603000006500000001a73000017603000010a61000043f03000024f5000000070600000175100001f606000024f1000003210000000d321000024a1300003ea4000000a60400002f100000016b6000003070400003eb60000008a4000000aa70000014603000019a0200002a704000017b51000022a53000021a2400002022100000a60600001d10000002820300002bb42000005721000005b60000008a2000000a203000006f65000024404000019e02000006e53000020a7500000260700002ab2100000aa03000007b4000000db0400001820400001fa74000029b41000028b1300002860300001ab0200002720300001c704000000a74000001703000043e4000000a603000027b4300000e10100002410000003da7000000d304000000716000026b0200001771400001af0200002760300000b50100000270300001260300000d70500002e303000005a50000025b43000038704000024e40000000a04000023703000021100000018100000009714000017a71000006e4200002d60400002e70300001ea01000043e60000015b52000041500000017b6000000da71000006e6500002fb21000023b13000022b31000021b41000007a60000043f60000024402000006e6000000b10000000aa21000007a4000001da40000020b53000001602000003a2100000db2100002d706000013b51000012b6100003010000002450400001fb41000012607000003b7000000be3100003c31300003b312000012707000019e6000000810000000b10600003d604000020a21000005b4000001db23000005a7100003c71300002060500001cb13000022640000019e53000001b1000003370400003ea5000001ba7400000d77000003ea3000001a406000016a40000024f5200001aa6300000c10000003a704000018206000043500000031603000041e6000003ca6000000610200002860400000d37000003ca50000002606000023621000039204000019405000027a0400001cb03000019a54000024f53000024503000001a1000000fa40000027604000010b5100001260400000bf31000006502000001603000006106000006e0300000020100003960600001a40400000410100000a00000002020400001da21000001a6000001da50000037b50000024f4000000900000000360100002f34000002ba4000003eb20000004106000013b60000024e15000016740000037321000015b40000005a40000006e6100001bb4100003273000003a705000002100000009605000024f65000013b4000003310000000cb5100001ab3200002a10500003772100002eb6000003b703000006000000021a60000023605000015b5000003ab70000006f51000019b4200002aa6000003275000001af3200003b603000009a21000029a0400001f607000006f4100000640200001bb3000001db61000002603000025100000041e50000019f4200000400000002960400001a504000018a1500003ab0400001761000000a100000019403000021b61000021a4100002cb50000007b3000000910200001db50000003000000000604000024101000038100000030703000043e0200000650600001fb6100002c730000002000000010750000024405000021321000022105000005100000041e02000016a6400000100000000010000001a730000031100000024f30000021721000005b61000025a4000002eb50000004b42000015a6300000920300001e105000019f13000014a1500001af5300001a50300001fa0300003a360000006f03000009a03000003b52000009603000019f14000019504000003a40000020621000011a50000017b50000018b53000017b13000024e45000002b63000013602000013a63000012a7400001f604000028606000018607000010350000005303000025b4000000000000000fa6000003d603000001b13000024e1400001ae65000019f03000017a60000043100000004b40
  | 8 => 0xe51000000405000000a52000000403000000b20000000f20000000401000000503000000f41000000f42000000502000000e54000000f64000000f40000000e20000000105000000404000000e34000000e53000000e42000000f30000000e63000000e40000000e32000000f62000000e21000000505000000101000000f50000000f52000000f51000000402000000e41000000a50000000f32000000104000000e50000000f63000000f60000000102000000f21000000e62000000e60000000a61000000734000000f65000000e52000000e30000000e10000000e65000000501000000f61000000100000000e31000000500000000106000000e64000000f31000000000000000f54000000f34000000400000000506000000b41000000e61000000103000000f10000000406000000504000000f53
  | _ => 0
def Z_I (s : ℕ) := bar 113 (Sgen 113 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 2 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 2 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 27 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 27 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 135 150 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 285 0 = true := (@span_join (Z_I 5) 150 0 135 h_5_0 h_5_150)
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
theorem h_6_1350 : span (Z_I 6) 86 1350 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1436 0 = true := (@span_join (Z_I 6) 1350 0 86 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350)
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
theorem h_7_1050 : span (Z_I 7) 105 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1155 0 = true := (@span_join (Z_I 7) 1050 0 105 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 70 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 70 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346400844126723939103613900554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 113 9 (fun x : Fin 7 → Bool => (340282346400844126723939103613900554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (41 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346400844126723939103613900554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [11, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 14], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [13, 15]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346400844126723939103613900554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107976__k10

theorem PEqualNP.Outside.V_meta_107976__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346400844126723939103613900554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346400844126723939103613900554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107976__k10.upper, PEqualNP.Outside.V_meta_107976__k10.lower⟩
