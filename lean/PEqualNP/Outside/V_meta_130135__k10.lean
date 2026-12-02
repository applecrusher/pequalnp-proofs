import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130135__k10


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

def rows_I : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31, 31, 31, 31, 31, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 1, 3, 5, 9, 10, 16, 18, 20, 24, 32, 33, 34, 36, 40, 1, 3, 7, 10, 14, 16, 18, 22, 26, 32, 34, 35, 38, 1, 5, 7, 13, 14, 16, 20, 22, 28, 32, 36, 37, 38, 44, 52, 3, 5, 7, 10, 14, 18, 20, 22, 30, 34, 36, 38, 39, 54, 1, 9, 10, 13, 14, 16, 24, 26, 28, 32, 40, 41, 44, 1, 3, 7, 9, 10, 13, 14, 26, 35, 41, 5, 9, 10, 13, 14, 20, 24, 28, 30, 36, 40, 44, 45, 60, 3, 5, 7, 9, 10, 13, 14, 30, 39, 45, 1, 3, 5, 9, 16, 18, 20, 24, 33, 53, 1, 3, 7, 16, 18, 22, 26, 35, 55, 1, 5, 7, 13, 16, 20, 22, 28, 37, 52, 53, 55, 61, 3, 5, 7, 18, 20, 22, 30, 39, 53, 54, 55, 1, 9, 13, 16, 24, 26, 28, 41, 61, 3, 9, 10, 18, 24, 26, 30, 5, 9, 13, 20, 24, 28, 30, 45, 53, 60, 61, 7, 13, 14, 22, 26, 28, 30, 55, 61, 10, 14, 26, 32, 34, 35, 38, 40, 41, 44, 3, 9, 10, 33, 34, 35, 39, 40, 41, 45, 10, 14, 30, 34, 36, 38, 39, 40, 44, 45, 54, 60, 7, 13, 14, 35, 37, 38, 39, 41, 44, 45, 55, 61, 16, 18, 20, 24, 32, 33, 34, 36, 40, 52, 53, 54, 60, 1, 16, 32, 33, 35, 37, 41, 52, 53, 55, 61, 16, 18, 22, 26, 32, 34, 35, 38, 52, 54, 55, 3, 18, 33, 34, 35, 39, 53, 54, 55, 16, 24, 26, 28, 32, 40, 41, 44, 52, 60, 61, 9, 24, 33, 40, 41, 45, 53, 60, 61, 10, 18, 24, 26, 30, 34, 40, 54, 60, 26, 35, 41, 55, 61, 14, 22, 26, 28, 30, 38, 44, 52, 54, 55, 60, 61, 30, 39, 45, 53, 54, 55, 60, 61]
def xs_I : List ℕ := [0xaea00f002eb102eb103bc9083b6c9036b4830761c1e1ec3f43f0f87e5e805e5e80b401c407a01c40fff000f803fe003fe003ff8003ffc003ff003fffffffffffffffffffffe0007fe00000000000000000, 0x333375aec0001377bb90821091b51bc751ddba103688376a113ec113aa08a3ac094eef484a7778852ffffffffc00003ffffc000003ffffffffffffe003f803ff8003fe007fe0007fe000fffc0007ffc000, 0xffffbc643c1e23c1e13d07a13ddfdda4090bdffb60513fb7fba49227cdddc8c9118f75beef4251084fffff00000000000000000003fffffc00003ffffc0003fffffc00007fffff800000fffffff8000000, 0xc5c5dad7777bb800022204422e1ae1f86e1eedbdbb7d820422080445f1eef5f1dde046108c0462118fffffffffffffc00000000003fffffffffffffffffffc00000000007fffffffffff00000000000000, 0xf9f9ece7b85c3f85c3fc1783f00301000013f1de3c5e3bc7bc2f1781010f01001e087820f007801e0ffffffffffffffffffffffffc00000000003fffffffffffffffffff80000000000000000000000000, 0xfefe0f783f9fc3f9fc3fe7fc3fe3fe3f8fe301e000603c07c030180601f00601e00f803f007803e00fffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x3
  | 3 => 0x26
  | 4 => 0xcc
  | 5 => 0x4c8
  | 6 => 0x8b2
  | 7 => 0x442
  | 8 => 0x37
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xbf5127f89ce84552252b30c8
  | 3 => 0xe0fb9420dbcf1176c9f63d32c5594c45c32c399eb67d133eb28ef29bb02829c7ae62d419ac5e73f1abca873da392415ea16ce7519b9d3cbc9b211b6d9006dec88ed87ed58994b12d833c21f7827e43957b2ee2f6797d2dfa6c1205d25f247a87528f242f4d5de28c41377a6f3e5ed94f3cb050e5386b153d354712a22568f3ad252b30c82252e6d01ca43aca0e38643f0a6f382201a0ab71
  | 4 => 0xff8a9bd2ff248e5cfebffa1efe20606ffce737fdfc98e47bfbff7e86fab73658fa07c704f8efceb8f8dc92c7f7a36a55f43b7895f3e32d24f1e5817ff0c4ad6eeffa22eaef68153eef0ef5ebee1b2d58ed59f195ec2b91a2ebee711bea90ca0ee9d5f1b0e7e21b2ee7467208e6e7c3fae4b9ccabe3e82af3e2fec56be2db4d9de2145e80df986006dd3621a7dd00132adc6eac1cdbbd09a9d89930bad7f8595cd76d3ebcd66c1e13d504078ed44977c1ce0ff13ecd9b014dcaab2fe7c5ced710c2fd99a3c1df6332c1a2b88ec117610bbf0a6bb2beb7ede2bbf96e86bb51887dbb4fbea3bae56e5eb9e8049ab8b93ba1b7f1dd5cb4accbc6b34f0011b2a63b8ab29b26eeaffcb1ffaedd2131ae60ffe2abf8327faabf0a0daabb84ecaa9a8a8aa8748933a8233810a7b2f6d7a7342525a679ce65a49bd849a346c33da250cf629f87d58d9eea69fd9c521d219b211b6d9a6505239a25ae189a0363b296bf48b3967c066c95be280a94daacb2949742369426fbd79315c5ed91f2f94c90295aa68fb441e78e6ec76b8e587a888cbd126f8b872c8d8b5730648b312fa8827e4395818d057c7faf93067f51ea477e6a96417db1894f7c26929b7c11498979be573b78ce338c7796961677116a0f76f43a0e763f74f772645efc71d1d1b26ea3d8856e524f0f668f7d3d668e11b46666cb5666159ad065cf08a461d7bd7c609dc70160913f285fe1cfd45ef3be3e5db8abb85a8ee6fa59d81e4f59d6feea5750356b568ebfa155777fb254775ee4540dfbcf53e9d00651fd389d51db127b519ebdc450e31d0747ee67504707507a43b110c2420b0beb415a1c5a40435b4d3fec27dc3e3956933c76c6973aff8da5399dc4c6396f7cfe3910613238b5263e38a8d822386b153d373482c73678145635db27bc3592cb4534ff0b723293778d30e53fe82d916c942c15ee042973829b274950042458bec322545e9b217848b42172c4092129c7731f8af5111daf1c9719882c08192908e118fea6291762d1fb14e08fe613d0261013459b4210fde7970f37b0b10f1ee8d00c869bf40c559d790bb5e6eb0b78c6640aa864ee09b186c3091d9a0f05fcc97205cf476404ce697f04c405ca02212e18015d15e2013989e500e55430
  | 5 => 0xffcf45c5ffa75755ff8c540dff6b9328ff37f170ff00563cfef64793fef58542fe9db9dcfe8b18f1fe8084e8fdec7faafddfeaa8fdd0ae83fdbd26d9fd9f4217fd7df4a7fd420f73fce3a1e3fcdd393dfcd0d088fc669612fbe8380cfb6a706ffb30f3b6fb28c918fb21ffa3fa92ab7cfa90dfeefa8640a9fa54ca1cf9ef0582f9eef6c5f9c8295bf9c635eef90cf4f8f8efceb8f8df2263f8d1a21df8a8b202f84cf0d4f7ea0c56f7280f68f71d8023f6e70bfdf6cb2649f6ca63f8f655639ef6410501f63ea9e0f6324cb8f6318a67f5ade38bf59e8385f499e6bbf403b25af3e3d785f3ca037df3a846a9f38fcbfdf354be2ff34de475f2e86003f2d8447bf2cb42d3f29564c9f2857de1f25201b4f20b0339f1f091f4f1a4db73f186ebe1f18477d5f1785172f0e36daaf077538bf05a6a92f03ff79fefae9091ef8d636fef4847c6ef2bb16eef0f8287eefcee1eeed420d4eeb1bd82ee982c2dee8635d5ee24f33dee1e7f23ed41b039ed2c0e3becc00708ecb6fe19ec6ec571ec643968ec610dcbec406de0eb225e51eb0b0307eaeeca88eaad2331eaad01f8ea3bc2b9ea153a07e9e7e3c6e9d5f1b0e9c8e279e9c18306e93d30b9e93a3065e934e139e91943ede8ca5590e8c71c48e8876e05e885b3a2e86579a6e85782cbe843ec03e82d0c1be7c48251e7895c36e7716826e6e91ae7e6c5c75fe699eb29e6544b16e51d52d2e4f7f511e4dd9884e3e31695e3dce1b8e3b9f4dae383f0f3e34eaeb9e34dec68e2fabacfe2dd6676e24fcb96e2474ef3e219e562e2186a44e210a16fe209cfd5e1feacb7e1a54d3fe177c7dee14fd5b3e147ce1be13b0f67e1120f6fe10b45fae0fcab8be0ec3166e0dae5c2e05a1b4adf986006df74b932df4b3b13df40ce44def84fbedebc431cde9aa615de992c97de0a8feeddeb145cdddcd1c1dddb6d9cddd32e9cdd03814bdcd2f5b1dcccd3c7dcc60a52dcbadf0fdcb2773adcb175a9dc33fa36dbfd10c2dbe60689dbe567e4dba863bedb2bf3efdb017a01dab0ffa7da996c27d9ceaf1cd94ca694d94049c6d9015193d8c18ad2d6dde507d6cb53bad66e0b4dd63d7e18d6013325d5df6ea4d5d10dabd5a38de5d58b55ded5897374d5654961d523ca51d51f47a7d4a7d467d48f0c86d47c4f2ad459a360d4574580d3cc7c7ed3ad553cd3119d41d30d58ead30aeaa1d2d6a89ad2bf18e1d285de5dd275cff8d23b933ad1f7d257d1f6bfaad1f1d2c2d1b1f497d1a38dd2d19a175fd16d24b7d13b2b3ed1360eced12ed945d129a758d1260aa1d0f7d47bd0e8ea1ad0966988d025b7bdd01888a4cff45b20cf3952fbcf21aa79ce9429dfce916cf2ce8dbdc5ce715078ce2552d3ce0810a9cdc08fc6cda8be21cd9597dfcd5e522acd4c7c43cd27e90fccbca374cc87db64cc58ab9bcc512de0cc3f3928cbf92016cbb8544fcb6ced28cb31c1d1cb2cbdd7cab08d78ca3e8d35ca342980ca2c14d0ca0615f2c9505c37c91009f4c902e20bc8d25c95c828e4f6c7e17e2dc7c81c8ec7c3394fc76cd897c6cb8c74c6c15d81c6690895c659d580c65577e6c64b6c59c6462f2ec61cd441c5f4d3ddc5e6f0b7c5db0b63c59ce9c8c52c02d5c519b9c6c5171c5cc50faff7c4fabf8dc4e0af9bc494b217c4301dd9c40ca00cc3ce2bd7c3cd2058c338403fc3377deec2f3e062c24862bfc2090836c200f386c1e72118c161fb0dc1253aedc122c1c8c11e7178c0640cc7c044c2c7c043a45bbfdc45a9bfa5b108bf77eabfbf0966cdbefc135abeb94542beaaaad3be7edb29be5ff273be5c0d8dbdf4154bbdda6effbd5d7b8dbd19f1f8bccffe9ebcb58e51bc7c31cebc26c46fbc1e526abc0ddaafbbb46da8bb51887dbae34b6eba82fdadba74099aba38739eba34e791b9fc1037b9d5ef7fb9ae23e3b9948f2ab955ef94b95350dfb93638e0b91a529cb9183fe5b8d4b650b83b6a9eb7e188c7b7dbbcbeb75bf5e0b75875cdb6ff54ccb6c7768db6786f1ab66f8a1ab5d8499fb590b3d7b56b4ad0b54bc167b53e09c1b4aef550b4a4dd54b47ab349b40e992ab3d73d3eb3a897d7b314dea5b2d31a3eb2ca1550b28a8fa7b22a4e72b1e0d5f9b1b0ff26b19bb55db183a8e5b17ae90cb15e94d6b0ed1e9bb0ec7db8b0a99506b06de032b03577a1afe4aef7afc95d82af991aa2af920196af8b632daf5ff3dfaf581e75aef01ee6ae861027ae7dbb65ae60ffe2ae4468d0ae2425a6ae004a86adfe55c4ada4e998ad7f2965ad6f2e55ad65928dad12e877acef40d1acd5cc80ac57e7b5abc451baab4d850cab2a128aaa835a34aa6b75a5aa40d47fa9ff2d28a96743fea9584eaea939edbda90a836ea89c99fea89870aaa85d0a9ca7f8619fa7d726aba7b2f6d7a77f1612a766e04ca76041e3a7342525a67b5373a679ce65a679cc2fa6529a1ba5d3347aa5a6550da532ddc1a525c633a49b10b2a3ec0f32a3c0be54a3b6b1dea3812d03a3693f1ba2f4265ca2e39070a2bdaf3fa268832ea260ac32a250cf62a227a7eba221ba7da215b335a1decfd7a1a1d58da187e97da172b2eaa164ae4ba13c22b4a12d2d64a12865c4a12749f2a10ecc73a10802fea10446d9a05d4ff1a05c4c0aa04ef8f4a04eb582a02e9641a00f0d6c9f7cad839ef2f8539eea69fd9e9714d99e392bd99dbadb279d5c99e59d03837e9cfaa4e99c521d219c39efed9c30dca39c1814499c134cea9b68c3639b3771db9b3644029acd1a3d9ab957c09aae6ca39a99d548994db9b6991c3ec898fc28a898c56c7798be47d6984074e098239438981394c997ed207897c703269790dbc8979019779747533d96cf7f4296bf48b39661f5d295be280a958b75c995493a369531789b94db820e94c0ecf7948ddec79423a0839421c4a893dafe4793ce592193cc076b9396601f9390134b938014f9937d90779365067c9354196e93194a18930c509193044d929302179592c882f69291227191a72caf9144d94c9103fe8e90f0497290e5439b90b859289093268c908818c5907bb14f9047a821901f21038fe8737f8fd67ec78f9f2d578f6677108f4f99ee8ec403768ea0fe1f8e22fee08dbfab248d5c64a78d54628e8d283e9a8ce6ee978cbf50228cab75168c0575738c0502bc8bd9e55b8bd77d388ba337d78b91431f8b7f01918b526f2d8b0a5e468ad715808ad67a8b8ad11baa8a7ec7ce8a514e848a4663078a3cd4918a341e8389cbaba0898fe9a589044ce188d8dd4488509005884aae89881f5e22881896ff8778f939874f86ed86915d408653d95b863e3dfc85f798e985cf30d6859347d88526ded98511b62784c0d5ba84b5b71784a71ca884636c758461b9ee842871808404b6e183d3bcd683aec41183a99fce839233e5836621d5835b4d2f8330077082ef490e82ef1d5e82df3cfc82d656ee8285db8382850f9b8253a684820d96e981e3bcfa81d0acb081923384814ada608111f74a8101675d80c1ac3880707b6f8050642e802311e6802298157fcc023a7f7d08127f5828557f0adbed7ee20e977ec64a0b7e295f5c7e177f877dcc2d307d9289467d6201177d420ddb7d2079017d0804f37d070fef7cda68d47cc9c9417cbc2bb57c95d9357c8b16c37c6bfbef7c3698a47c2381737c1354b77bdd5c6d7bb0e0f87b9dbf137b6057777b5fe4a67b0dc1d17b0c96867aab7a7b79d1d8af79cdf62979b84e2579a6afcb7986f18879557f457935075f792da77e78d82db178c797ca78bf23cc78b1624f78aa156278615a617826c04778165f4577855b2076ff490676bc96f576a69ac4768441d8767bf6b976323f2f755c65b4753f26147517a1f17512e21374e31da574bd54c7748f5dea7440daa5743b098f740b562e73f139b773ed806c73e4012f73d1239d7356608f7334c35c72d958a672d8792b729578737233a2b371cb244671b6e249715bd03e710b93827102863470b908cb70ad0c67703a246b70385f1d702ba8a7700e86756ffb9efd6fcf146b6f9f4ffd6f01622b6ef42ce86e7b16886e729d4d6e6fc2c16dead15c6de880346de536cb6ddc6b056dd38c3e6da93caa6d9bd9a06d935bcb6d1802c46d16e35f6cc667f46ca4d31a6ca448e06c92337d6c6ff7996c4e235a6c33df9d6c12a66c6bc10ebe6b9e14e96b6dc3746b5295de6b5125d96b198f866aaef1406a9019e06a38c7c96a0f3fae69e34f1669cea4166919595368fdadaf68ba21146867195e67eea3f567c0f31d67610572672f938a6729b47b66cba3346617a83e65d0a477653d1d12651af6f064c3802d649f489d6490ae2e645a8db863cb7cbd63835a34637593d063338806629d1cca624a31c261c240dc6194e2a5618ca1bb618ba5a6616fbb9c60ee380960913f28605a0cf560330ee3601c94ec5fc382ab5fb505925f73876d5f6ae0075f536e845f23aa165f198e1e5f06a6d05ede57cf5e45b2425dff70a15d635b255d594f225c558d755c4a1f655c2f6c6e5c2e376e5b736c615b2e4bc55abacd5a5a70418c5a4ad06d5a4734ef5a0765f15a05160c5a00769a59cc4c8a59c153ff59971f925915bbed58c4022b581051cd577704ce56f0fd9355cf6021554af0605545f73a54e01b7454b19fb5542a6c2b539a7911532c0c5151d5555051bb5ae45182916251793b0850c7541f50a1536350952f1d501f21374ff129574fe530834fb4b4e64f89123b4f5621784f3f0bba4eb1ed334ea7909c4ea45e604e5e7a874e0de9f14def9e7a4cdda93b4caf61734cae6e9e4c7e03464c7838db4c4262894c0835604bff31944b8132554b44dad44b0750584ad8e95b4ac6db954a74673c4a740e0b4a6e15a64a20d4ba4a1ce0a049eb1efa49dfebff4945ae184931e1ff491b0c3148cdbf2a48a3b29a4846af8d483eefe747ee675047cbc241476aa0f64767c759471bdbd146bf019f45d35c0245c382b045a5e352457cec2445737c4144bff2bf4491e8e44477806a444bcf714401e07043e5115443b5766c43af19d64376d799436347d9435b9a244284cbab42717f75423b6a8c4201d83341d71992411d299041175c5f40d1510940b161eb40b09f9a407d3bd340391e7c3fa43da13fa37b503f55d2793f1f4e7f3f1e0c313f1012163ec8a8b23ebcea013e8de0b63de9a2fd3d7ac2083d4fc19a3d3330fc3cb367103c7ee8ed3c2ac69e3c2781dd3beb3f9e3b8a55223b655eae3b3436b73b0130423a89347939b8991839abf848395fe22539131eb73910613238ff4d7338fae6e238e4c08038d63fc638bae86338aee79038a14db9381ad093380bbacc37fc1f5937ef635437ba15583798a33837933f0b3741f56d37075db236f2eae736eefb0f3691c8b735e222cf35974b2c3590ca96358449263547dcc935379ebf350cb28a35067dad34b2a87e3477f98b3469abe83440983934302d5433e9e879333a3d64333373ef32d60ef832a163d33298a7ca326c27753183b73f3138318431331f3f30c35d5730ae28fe309e5527306a6a3930609c86305dad93303c4c78301f4cd32fe568f92fbd78952f342be32efcca912e6768532e536c222e28363e2defa6472da3ff9c2da387ac2d8a49252cede3972c68ed562c5f454c2c558fe42c3e8a9e2c2150b22c1871eb2bf6dd112bda9b9c2ba02d512b8fd3ba2b8872b82b1158ef2af84b112ae9b8c72aa2b6702a62e8d329eb26c729e2fa9629841290297e298f294e175828fd4bd128ef5d63289f268628220d532773bd6d274a98122710d5b7270cd96f26ef33a326bf6f3526b30f6926857fb7262f80b8262d3682261dad2b25eecd6d25a5eb1f259b35c02589c0772551f38f24fed68f24c2c24d247a831a243dcc0c241627be24158a2423cbbbc72385604f2375dbb323750c0722eab42322c79dc722be977d22bb84f322baefb522ba653f227795262225bdec21ad5428212fd38a2129c77320fe827d20b7dffd20997e6d20936943206789ac205ed9d42022af401fbdc5d41fbb08e71f9581ee1f4cb99b1ef5cb601ea5787b1e87ee1f1e8124aa1e75b40d1e6e46791e1752c11df28be11de849631dcb8c8c1dbdbe021d7ac9d51d523ce91d517a981ce572e31cc73f1d1cc1356c1c7b74521c6c19ff1c5d7e841bea68da1b5ef5b51b5ca3c71b55b0c51b4c01b81b4762351b2c208b1ae7a36d1ae11f971ab92dbc1aa3d7cb1a9c7c7d1a7ca52a1a7a4a751a6baa321a4b9f331a38df5b197e1f8a19780430193cade7192908e1190f2bd9189508a1186e5d2318547dbc18425ce31803ea3f177b169c16b10df8167a573116559eca164a92c3164355bb16420c8d1637698215a53cd415969e611585dbdb1526594e14b9c7b7149cfa57147d97f314796e5a140a8f9a13bf934f132a8f7b13063ba9130246901300ff4112ba024d12abd348128ea4dc120fd32a11ffde9811e0572711d10a5211557c6a113f53ed10e173371091cb341074eeda1070d9110fd8c8f50f85a9820f43334e0f421fed0f3f63000e5e4cab0e4ef2640e3b61bc0e25b7e30e0c48380df99a930dbc2f5b0d5ff3e80d2c7d670d202c690cfb916c0c2fb3320bfe1d740b9da58f0b946c800b2083750ada0ade0ad8f70a0ad1f63c0ac654cf0a2f31a109fe524509c61802096d21780960f88c0921347d090b24bc08d2ea400897b80f088211c2086df14a0799260f074002c0073f406f072dcb260723119e06ba4fcc06a2e13e069bd37d064d68de064adfd60636c71f0619123e05ff6b3305ce79490561bab005331504052565f904caf6c904b740fa040491e80353ea67033a076402d2965c02aee99402a7f9b802757c440217d992020b945b019af6b8015f139601021d2700f2f97700bb9d8b00ae3e1c0099d60f008a3bb7006c96c5
  | 6 => 0xffb9cd16ffa41dddff72d022ff71660cff5a0370ff508a78ff3d186bff28bcceff1320c0fef64793fef58542fed005dbfecb8304feaa0721fe8084e8fe6441c2fe593e77fe46637cfe44e7abfe11716ffe0be20efd8af449fd7ba72efd4489a3fd2ade84fd2a390efd08c6eefd0362c1fd006f10fcfebdc4fcfce110fcdb5e37fccc41c8fcb231f8fc9cbf64fc778168fc74c5aefc592862fc2e0088fbfbc123fbf097f0fbeb1cb4fbc7527afbc59817fba55e1bfb8c94a2fb7fb912fb575f4ffb410459fb2dad64fb1af31ffb076ee2fb00ee4cfb0077f5faeb2eb1faead125fae127fdfab14c9bfaac99d5fa76a163fa51d538fa45a9cffa16a001f9d9cf9ef9c6f53cf9aee5e8f9a0510af9820ee0f964a727f8d810e4f8aa611af8862a8ff840998df8298108f8118789f7e710dcf7b6857bf791b8f2f7790645f7600135f6fbc8b1f6f5d3a7f6f3daf5f6e651a5f6be023cf6b5935bf6a342f5f68e932ef67ee5d7f66cf11ff6410501f633810df621c928f61e4cb4f619c661f60a61bef6066409f5e60c46f5da8deff5ac702ef564af50f55ac596f55a75cef55085e4f4b03cedf499e6bbf48a6f7df487b290f46876d0f3e44560f3c38fd8f3896e0df388abbcf3142352f2fa6cdbf2f15427f2d8447bf2bf5e67f2ace426f2a115fdf28b1f88f2857de1f25e074df23caba5f226b3eef21c876cf1d9110cf1d15ee6f1c73584f1c5b39af1c12861f1b7311bf18f39e3f18895a1f16700c7f156ed96f14abf52f140b85ef1105107f0fff770f0dffd23f088204bf04ad01ff0225a6ef012da26efd30c89ef8b6431ef4e6e2bef46a1d5ef3968c2ef38ad85ef25eafeef0f8287eee9afeeeed0a767eeac187fee0f4a3cedfd9d31ed9f7ff0ed923109ed7900a7ed41b039ed2cdd26ecce3eececbabbc8ecb9addbec80f96dec7cfd25ec3d5586ec23331febf65892ebb92416ebb4d484eba72f5eeba051b0eb9d5a38eb8dd0e1eb7feefdeb4c296feb342e05eaf9e42dea75f4b3ea70efbcea6f1537ea6efa45ea3bc2b9ea32e603e9eaa6d0e9adefc2e9960717e991e3b4e9864b74e985addae9641899e93d30b9e92d0d35e8f58405e8e7a17ee8a52dd6e877ec96e85ad7d9e8409f2fe837c17de83532ffe82b136be7f73924e7e7b8dce747a9efe73132b7e722bf90e71d77dee70c60f3e7067024e6f8da20e6eef25de6e10fd3e6de06b7e6c5c75fe6ba1c1fe6a225fce680f735e6795c50e66ea633e6628b85e65c8408e6573b38e646ee39e6407702e63c2155e63b92a6e609a223e5f20a14e5d7ad62e5b51851e5b35deee59323f2e58d6434e56f1c46e52de98ae52b2c9de50d32b3e4f7f511e4df1fafe4bcdd51e47e0efee47b0fb3e47520c7e465ef16e4629f88e4159c31e402ea95e3e9189be3e5d7c3e3de6a2fe3bb27d9e388d09ee3877677e362af97e3586d19e3431aefe33bb042e32de1b8e3026e47e2e1e44fe2c6443ce2c2609fe2c19e4ee29d4ed1e25e0c05e2426eb9e23762d3e210a16fe1eb9808e1d40e54e1cda23ae1b098d1e1aede6ee18ea472e177c7dee1764e77e15a8c90e14fcf67e148288ce147f51ee100743be0ccc77de0c5d47be0bc8034e09c4441e08c60b8e051f31be0306b18e0295172e00ca033dfea6e2bdfdbcde8dfc9650bdfbbc2e9dfadf8cadf74b932df583325df4394f6df0e8583dee827e6dee7778fdecee933dec3d113deacd19dde992c97de6e5de8de55a64ede2c19eede18d05dde0a8feede052c57ddfd3311dde27b2dddde80d9ddd32e9cddd05733ddb28099dd740df5dd6b5d29dd69a2c6dd4ccc74dd4968cadcccd3c7dcc60a52dc9bc37edc65cfb8dc4fee69dc2131aedc12410adc0eeca1dbea7ae7dbc5c280dbbab679dbba0779dbb8685bdb6bc23cdb6affebdb542fd7db2162a2db15608adad74cfddacec073dab0ffa7daacbd0cda967d04da0b70e9d9edbba9d9ceaf1cd996e4fdd98b1b8bd97ab350d95e7b2bd934b852d91d0742d913b0d5d911d8a6d8c6b162d8c18ad2d89ead85d89ab331d8765f5fd87122f7d84a2aabd83cac86d8209410d7bd470bd770024ed7507addd70e104cd709b16bd6f97d23d6ee026bd6a3c7e9d67824b4d66260d0d656b165d62bbd3fd6198f87d60b5aaed60aee58d601eeead5edaf13d5e0de21d5da473ed5d211c7d5897374d5884734d548ecabd5403bdfd53e817cd527058dd51e4780d51d045cd50f3155d4f5cd38d47c4f2ad4740103d455a59dd4520856d41a1173d3fcfdd9d3f0dd5ed3a81ebdd3a3f13cd395db99d395b3d1d373017ed369be49d355878ad31e788cd31c2a1ed3047fa5d2ca51f5d2b67faad290501fd207ccdad1e2b5fcd1baf06cd1b8f001d19fd6e8d15ffa41d133f9c0d11c1115d10f6164d0faa890d0fa26cad0eb0a60d0e37e55d0db6f7fd0c9f5add0c1e97bd090a72bd06b39bbd0307c4bcff572c6cfb4c531cf9f5557cf5d899ccf4dbf24cf442621cf363bb8cf30335bcf251592cf11d7f5cefaf88acef0559fcedd452eceae0700ce9429dfce916cf2ce430df6ce07dbc5cdf23578cdde1500cd785813cd5e522acd5d4344cd4008a4cd0949c5cd08cb4eccf5a74accb2c1f4cc9ee854cc9deedccc9633d7cc95d409cc933554cc512de0cc26e70ccc1304f4cc0bf733cbdfea18cbbd8c94cb84fd30cb7e1bd3cb7b4f13cb73f0d1cb6f8ee9cb475983cb3e9cffcb35baf5cae8b995cad61b97caa338baca7a268fca70f789ca3b1a7fca2c14d0ca1c99eec9e147eac9e088b6c9c8b4bdc9b72ae2c9b36367c9a35709c9505c37c90a5cbbc8f2c0c7c8e0968ec8dcb653c8c40e1dc8b06ba2c89ed463c8966e10c89632bfc851c783c842ba12c83629bac7dc6f7fc7dbc339c792aa31c780a832c77bb811c76da456c75ad56dc753f4f7c7313b75c72eb529c70b1a6ec6d5c1e6c6cf374cc6b13d62c675a70fc67240ddc644fb20c62bc141c609f9c5c605530ac60006e1c5dcba7bc5b2ab62c5a08fb2c548edacc5177b10c4fc77c8c4e0af9bc4dc249ac4dbb6e3c49a82e3c49a18f9c47079f7c4666b4ec465a8fdc44d7750c40ddd97c402bb0bc37084e5c340c077c33b4208c3275059c324936cc3245331c2ebffcdc2b2332ec298a1d7c286e057c2713783c2559a37c2306b67c230035bc21c8702c2183218c20e59e7c200f386c1fb8761c1d59a94c1c3c44fc1c209ecc1bd9fdac1a1cff0c16d6fbac1365d2ec12db779c1154205c0e02fd7c098ecd3c0960363c0854a58c082399cc067c196c002cf37c00103a9bf8c624bbf384d16bf14cb64bebf3b4abea7b94bbe861c18be7d18b3be589e6cbe4f461ebe29d1e7be09da67bded4287bde382b1bdb64bb9bdab5a1abd3066b7bd1c7d02bccffe9ebcc7f34ebcbe545ebc983323bc91ccecbc5cec3ebc50c7bbbc3b4a04bc3a87b3bc23426dbbf87e27bbea33dbbbb128bcbba27073bba1ae22bb3dc15dbb104be4bb0275ecbaf931e7baf78c07baf780c4baed9b96bacad853bac0de83ba800a97ba74099aba72c64dba48a945ba4894a3ba0a0a76ba054a1db9c49ebfb9c11b7db965a203b9424e70b93b84fbb9368f87b9186a64b9183fe5b8ffefb8b8e6043fb8d4b650b8be534fb8be0830b8b21afbb85564ffb8263e0cb8219a16b7f5a19cb7e188c7b7d8af5ab7c2256fb77b26f4b75fc6aab7267a50b7191e96b714ff2eb70e910db6e8752db6e30ea9b6cb103cb6b2451cb6981454b6941a00b671f6edb66f8a1ab66ae842b64429c5b6147eadb603210db5deb91db5a090a7b590b3d7b58b2a6fb5678c60b5619ef2b560986ab537057bb5225cd3b51eb44cb4fd872ab4b86b81b47fa642b46d11d9b46a4a15b425a671b40c9094b4084fe8b38edd69b38ea2deb378686ab36e7ab6b355f963b330b198b32a203ab2ee112bb2deddd3b2dc9affb2c533f7b2c4a6fdb2b1d3f4b2b18997b29c31f6b22a4e72b22721d4b21cfbf0b1feee1db1dee92cb1d45d23b1d13186b1d02af9b1cae31fb1997d75b18788bdb1632518b15aa606b1271a9ab11920b8b100a3e4b0fabf9cb0f1c9d3b09315e9b0819152b0550f7eb03577a1b01d25b3b01ccac2afc95d82afabe674af920196aefaaff3aead5474aea8a7d8ae9feef2ae91246cae8967a8ae7ff84fae7dbb65ae3a794bae374003adf791c0add59d61adc7a686adbb2680adab665fad945f55ad649062ad62c479ad299a2aad234b4fad08d2c8acdcfe62ac593ea2ac35eb1aac2b5ce5ac162705ab84679fab48cd4dab30eb09ab09a488ab06e79bab02b094aada1306aad0c03daa9522abaa8d768daa7556a3aa6818ccaa57ff8caa4dbc3faa40d47fa9ff2d28a9f9ba31a9ea7918a9d3ccd3a9cceebca97782a2a96743fea94d0573a939edbda9348bc0a8c6a889a8bed274a8be1023a8b4b3e1a88d2b63a876654ea86a5e58a86a2dbda85a2874a81ef6d1a80b5456a7b772aea78a091da780c52aa77f1612a76ed072a75d0973a74466f3a71570faa6e7eb99a6d3deb6a6bff96ea6bd74eca6ab3322a6a18f79a68bfa34a688d28da682332aa6443207a64099f7a624b11fa60c2616a5d106e6a5ca3f05a5c5d6e0a58a2138a57129f7a512acbba4e4dceda4c89e1ba4b0f1ffa484bdc1a470c90da43129a6a42c66d7a4252810a4155ae7a3d40e0aa3c15402a3c091b1a379927ba373c086a370e639a3435257a3388527a3185a9ea310e1dfa2d75053a273a506a262418da25ac909a25280c2a23f2bbda23cf782a22b02caa2229af5a2217f74a20eb2dfa1d32ff5a1b898fda1b34479a1ad55d5a1ab9b72a1a41df1a1937345a18b6176a1562a44a120b8dda0c8586ea0ae4925a0ab74b3a0a92ee1a09c17aaa071a72ea05d4ff1a04eb582a024fd71a02123629fe66a9e9fcedf139fcd52e09fa124db9f4559e89f3ed2d79f1fc7dc9f01ce919ef49b779ef3497f9eebd1cd9eea69fd9ed18d3f9ebcca4f9e9253a29e7a68839e766e2f9e71754e9e1d05e59e11001f9dfa6a789de3eab99dd00ff39dcd14379dc028c39d9d18d29d7ca3409d5c99e59c4431569c3b77759c1814499c06085c9bdceb359ba959ef9b50d2b79b3771db9b31871a9b2377629b13b1a09b0c11709b043c4a9affa1a89afb79999af9972f9a8f6b629a80f2da9a22a9ca99f9a66f99daf34b99d141b599a80425997823c09964f32a9957c10d9955686a99457947992e372c98be47d698966daf98579cf09846cc55981394c997f6021897c9919797bb495497abb6f597a350ea9785a89e97508a5097449b569713a14b970b970f96e9844396dd487296d28b1196d2185a96c16b6b96bf00a296ab4ef9967bdb51962cd92895ff853695f1e49b95c4f41095b46ac7958dba8e954a30f99532e818952cddbc95128565950bee5994ea2f6e94e1dbfc94aa49959491ee2f945703709412614894044d9a940190ad93fa681c93e1743393da8ef693ce5921937d9077937834649318e1dc9305bb9a92e504c392ce75e592bc9ffe92980cca92420384920dcb27920cbca892062e8091e8074a91d1ef1c91c7fc1a91ba498e918ebd69916943d19159d6d19121a6d59103fe8e90f95b2b90ab3ac390a77ee190a1e58c907bb14f90605d76904cb2879031f7de8fe8737f8fcafb388fca98558fa6cc3c8f9c388b8f8988f68f630ba28f53392c8f43d22a8f06cf288ee075c58ec830558ec07ff28ea03bec8e9fc91b8e802daf8e55e7588e4da6468e4280508e1dc17a8e083d288de4e9938db12a238da34bc78d9908b18d89497d8d7ce0d18d51a1e88d3840498d335d0a8d11bd248d07c6ce8cf2644e8ce7641b8cdcfc528caaf24a8ca6bb438c7f284b8c6e69988c3ed82b8c3bb02f8c31813c8c2d785e8c0d4c398c077c3f8bd9e55b8bd92c508bc9f93b8bba4d3d8bb652e98ba337d78b91431f8b90d3ce8b3b4c888b0a5e468af3360e8add391a8ac53f958a9c26908a9987c98a8740178a7ec7ce8a39828889c4264d89c3018089b63ae4898462ad8981267b897cc3c78951620d893e4f92892c5e3e8904a90288a863fa88a7a1a9888990cc8864041d88617f9b882d28988821913d87e83cb6877aee048775119587711741875744d387361749872df87986dbadde86b64f2886955ea88692e58386774c528674a7d1867264138642d44d86298ac18628c87086185da085dcbea785d4308285b42bba85b3c81685af68668557245285265e13850ed7c9850b08bb847e7cb0847b99f984798a888461b9ee844b77f7843fc5a1841ace8e83f490bb83f2a67583eefee483cc314883c6427a83bf078c838dd359836c294f833c3b31830b6e1482ff06a482d59c5d82cd9f48829e3b0b8258b66e824bd31382402259822d77ad8228771982203bcc81f8446581ec558981ab3f9f8197e036819116c1818b199a8170132a811317828101672280e2235280c1ac3880b0b3678092c06780707b6f806d0bd580365e51802469997fe42d557fbd1b6c7fba880c7f9d84c07f7c0c167f6c33f27f49f04b7f04b2e57ece025e7eaf9ac47eaed8cd7eac74fb7e99bb8b7e8863a07e5973fb7e285ba77e06976b7de83c057dc7a06c7dab8e597d8c97417d4f24237cfce7a27cf4d9947cd2ca9a7cc899887cc4302b7c898a407c6bfbef7c21f8bd7bdfadd57ba6fdd37b754c647b63fe357b5fe4a67b5a6b397b486d5a7b38e2687b0d08e87b00d7927abbe5227a8a7d457a547fe37a15e1107a15010f7a0cd1ed79ead70479d6520479d2148e79b8c10f798b4f3e7986f188796aec8b7960dbf6794760f979475b997918bb927908bcc678f4e06878b7abfa788d8ef278850260784b7b9778433df97826c04777acec8477a6e8a0779a722d77572070772f6aa47712972c770b613276f3824376eb0cc776d3a16b76b2274976a937b376667fc37662b9d3765d425676406e7075eaa48d75db762175bd1abb75b4418f75a59b5c7539813d7533c27f752f6a9675093e5d7502255174bd54c774a519ad74a373aa74890f72744ea48d73eddf2073d1239d73b48c8b73b1ec247373660f7372f35873706e41736e797f735f364e735c7961734a2b1a72f4ea0772ef4d2072df52107282bb8f725f648c7245f03b72295e9971fd1f2c71fbb2ed716f05e77168b3db711c3a4f70ff226970bda8c770a33f9a708c8ab0707073e77043d3ca700623776ffb9efd6ffb938d6ff1b0f56fd76ec76fb0f83a6fad6ca46f6f50e36f4057306f2cb7de6ef8ce926ef7213f6ed767b96ec7346f6eb9da0a6eaa11786e591ecf6e3332e66e2f98676e1b68a66dfab1cf6dacb5c06d9551736d7979376d68855a6d64345b6d4bfa856d474a666d0138746cf12bf86cef39cd6cdc7a5d6cd704076cb9e6c16c99f5516c5dee286c40a3dc6c2b383f6c03e6a06c01a3f76beb772e6bcd78bb6bc2bdd66b6830fc6b57d5586b5139156b4358356af4dcf66af44f126a95e9ee6a34be4e6a30e2086a0b346d6988aeef698366c7695c32ed6943e49d6930e20f691ef8b3690f449668ab0b0c68a395a5684f6004684739d26836cb9f682dd2fa682413546818b2806812b8156806bdc867eea3f567d0cfed67cccd0e67bc684f677fd8ef67576dca673ce9fa66f4427766da5d8666cbfff566af136a66ac466f66a626b26698897f66976dad6694796e667ef02e667d794766746a9466691202665d327166297e7d660c37806603a6c565ef82a665d7a8da65cd73ac65cc6fc565bf1caf65bed93d657f31276547dcb9651a43d765144e9964ecd13e64b8483b648ec57764631c0e645a8db86442ba526441101264345a35643122556407389463e6615d635fc7fd633d0fb263386a7a630f664b62f2fdf762ccbda062c925ef628a64f4626ac8a46240a32b620266b461e442d561c240dc61b8a63361a1005e619cf6bf619b0b0d61883804615d8da5615ba44c6139ab9f6118392d6101f24a60f3d76960eb6b8560d7349760c4fc9560a79596605a0cf55ffd7eaa5ff4ce005fd6ac605fcdb38a5f9147055f7594c05f3f16095ef32ed25ec116ca5ea293b55e8c62835e83f2205e7675905e6c4c635e5257fd5e0b5b095de34c545dc4615c5db3f2805d9fc2bf5d93b7f35d83b8845d81ec9f5d60b92f5d4324b95d1013205d0810315d00ff835d003d325ce5f6185cbcb6a25cac95365c81ca6f5c7fc0ed5c558d755c54a3ca5c3af4725c2f6c6e5c2e95f75bb66fc05baf92585b8694025b76850a5b4d8fbb5b3a96895b2e4bc55a5bc0465a4ba5c95a3110b25a14e52a5a00769a59fe028259ecb15c59eb308c5974e0c4596b4e0e595c39af59547e11594d6f0f593e7cdc593c2b26590e8a555907c0e0590683da5900370658fbdad058e1769858c78d6158852a56587c744c5874714d58425d38581051cd580a085957e877a657d25d605781ea9956f55ae156eefe4b56c80d8856b6bc0e56b4fd07568c85f15674224956606d2d5632d09055fc6c3155f834a755f1ac7755ebd50a55c76d0d558f44be55808a5d5558973a5546a282551770be5516fe075500841054c698ab54bfbda954b25148549c3af0549469f1548eab33545d0e0553f1466053e910cb53e3f82653878afc5348c7d4532fcedf52ea7ecb52e4293552e4221652dc4ac352c486495298625552952cb35275129f525f32f452571252524ff68b52474a4951ed2cf751cb2a0251a17564514a0916513a98fe5132cf70511a061151135b92510166da50f2a1d150f25c7750e8b3ef50c8235d50be05b8507a82014ffecf254feeeb894fe530834fd3a3164fc098224fb686c24facf84c4f9ebc7e4f6e83a04f3bcf5b4f3412184f0be0ee4f000d604ef88aed4eca39974ea543234e95dc214e4ff10b4e3d6d094e32506d4e26edce4e23ef184e14980f4e04fa2c4dc0b3c04dbad2444da7f14f4d8f81dd4d775fd94d69324e4d071b554cebdcbd4ce91cf44cc3a3dd4ca378474c9fc69a4c7119a64c5749594c5375e34c4a22814c2a35624c14cf754c13f2c94c05d88c4c0180fb4bf9aa614be1322e4bb70a414bae61b74b67bca44b5ab5084b3f54914b077a904af9f9cd4ae1293f4add96bc4ad323804ab34f454a81d9e24a5645384a51aefd4a47e9cc4a2f43114a1c28ff4a1740634a0bcfc249d1dda949a008b84974da9c497389144957eaf44954011e4943e091491ee7cc490e7f9a48e63df348e0217048d72fa148d6459048cb70ea48bde36548aedca148aa7f134892e46e487e6835484f60b748467aa9482e91fe482564a64806d51347a8e17847739b3446b6ff9b46821b05467a4d2f467a21d946718b184665412c45e09f2a45a5e3524592bbd0457cd00545285c604519c1f14519821c450de15544aa5d21449bbe19447856fd446bf9ab44651c0844641e9e4455e5d0440341cc43d9494b43cab1f243b5766c4387a3424352e171434b95f84347c0364302ad0142eac45642df2b4542882dfb427828ae422c4f70422a34b14227a65441fb3a7e41dc1faa41d7199241a6bc5f414d8028410de2ce410a45f6410151ae40ec64c640e320b840d0086140a481e540652179405346eb401b9e3640027e4a3fd5b4743fb745103f6230903f57fd2f3f550b1b3f41fc6a3f36c1863f1e0c313f013c203ef715433ef11af63ec8572d3ea52b1a3e5fed063e48516c3e42aa143e299d3c3e200c553e14f6693da2cd483d96e4023d8954453d5c5bfa3cf9a4a63cdea1383ccf879e3ca002653c6f6cc13c39fabe3b655eae3b61f1c83b294bf03aaf49cf3a99a0873a8305ce3a5341603a2d78823a113d7339b0fe6039ab2d4a3986de2439719fd3396fd7e4396f652d396d1af739615d72395da427395d91a038d6306438cb081e38c9a4ec38c6844a3899659038647b89385ac6bd38489ce6383a002f38188e5237ba678f37b59229376a12f73727060436eefb0f36b5c028369fb16f3675f1433667ca3936292c86361d302235cf0afd35cef80535cb7c0b35b0fe93359f5fb8356bc2b835487adf3546bdbe353f3826350f73b83507c2d53504f99f34ee559734ed389d34e7bfa434e1b8f834b37fee34923b6e348639fa3485cc76346a9cae3469abe8343e66f2342c0a3c34233f5533f723a433efe03133eb3a4333dfe67c33d8c6c633d70c6333b6d267337f1fe83377b651336089b633555a863319606532fdaa4932c1db9532796b5c3271c4813200587531e01b5431ca788531bcabde31b8436631a403583182ca273143fb5f30e3402430c2b99930a4f1ca309c7d50309a872c3092215e3089b341306e4446306732d7305c4f8e302fa57330255758301c816a2ff885282fd56ab52fbc5da02faa29a82f7f63692f5a0e8d2f5372d12f49d43d2f426c522f36d5a22f26cf062f0bb66b2e99bedb2e94f91e2e933ebb2e8dfdad2e897d0e2e7304bf2e6c05002e536c222e2a44cf2e185aba2dec30532de3652c2dd73d192d853cdd2d67ea6f2d60f15f2d5ec7b02cfebfb72cede3972cdca18b2cd6cf5b2c9e047c2c772e2f2c68ed562c5aab2c2c1871eb2c0b14102bfe60fb2bf6dd112beb4cd62be802962bd4ed162ba02d512b36cca42b350cde2b0f66c12af10c162ae9b8c72ac4d07b2a7b3a502a74b9ba2a59924b2a317b522a00d1e929f9f56f29e2fa96294a300529368d8a292cc65d28ceb8f528aa0cb528a3abc12816061f27cf16ea27a6d02e279ce86b2791c29e2790931f2781f8b027375f4a26fbc96126b30f69265e5bc42640e3b6261dad2b261c20a825f9e6c225cb0b7f25ca30b025b808a225b4b9c725a5eb1f255a1b93254fb79f253b87de2533a6662525294d24ec8d3624ebcae524db03c224d39e6d24bd889f247352192472e332244e7b8a243f775624158a2423f3edea23c0cca023b06455238c139f23676ee3234b57772335277e2326a925230342e422e2492c22dfd41322c79dc722c58df722715d44221b5dfb21f61e9a21f391a221c5b13021c418c121ba4320219e5b2921810a11216a2667214b381f2137085e20fc13d020dcc48020a385ff20a291e7206c61dc202af1151fe065471fd3eab51fb84d691f9502fb1f709a551f46d7f71f3177ba1f2677811f24bd1e1f1dd53f1f04f6ab1f0483221ec6c66b1eab291f1ea5787b1e75b40d1e51fdf71e4c943b1e2e3cf81e2b9cf81e1953371e1798d41df75ed81de13af51dbf6ffe1d8075881d517a981d4e15361d432b831d05fc771cf1ccb61ce728891cb32de31ca0dd011c9f067f1c8455e41c61214e1c12ceb51bf0520a1bd79c841ba4819e1b95ab561b9386da1b51d6171b019c4f1ae815f71adcff5c1ab0d3a51a988cb21a902c5e1a7fe7351a6daf9b1a503f2f1a02215919da079719cfa42f199a8fe6198861361959696a1958f6b3193f051d19314c4c190a9ccc18a8b09e18a19f25189dd5041897404b1859cad7183543a318319709180adb3e17dad9571792b59317845c9d1769e1b1175ac441171bb6ad1691434c168942f5167b67b5163769821622e39616127ad1160e9daf160e1c3f160552d815e271a115c2b2ed158f44f21557be071555543e154a3e9e151c828414f935f614e4059a14dadb2d14c6ab6c14554b5714403c321423b55614159bc21414821b13e0b52a13ca202c136475b8135a075c13389ef51326b4cd1308da8712e73bcf12d67b0512be315812bcf4ad12851005127f4dc112403ab612362c0d11f0281811e9e9fb11e955a311e85c9611e4a11211dda40311c9620711be336d117c1d5b1177ebbb116ecbeb115f6376115726dd1129f83310fd0b5310f66ba210df269110ba265210a48445107774131032085c102ea98d101d1db710100faf0fde39610fd155400f8163a60f672f8d0f500fba0f3aa1750f33765c0ef547f10edfe7ae0ea205ba0e6ce4e40e13d6550df99a930dd80a420db6d3480da5c5320d94ae960d7a63b00d78f7c50d3879d90d080dd50cc060e10cb9b0640c417ece0c2fb3320c2a2a0d0bee83a40be32d190b94fd1c0b33a66b0b16070d0aee3ab40ae39ffc0ad11b780ac8e6cb0a2372a50a0b0ac30a03b4e309f1c33709e7a42509c6180209bbf32c09a66cf0099e40bd09843ff409635e400955350f09259a2708e6fb5408de67ff08c6d2a7089eca3f0897b80f088f96f1088dec94086c57ba083847ea081b41f70815a7fa0806e71207fc890a07f4ef6607f4ac3107e4ee6507e1a330079df1710771fbee076e0d81075f33700754d44a07473d4d074396d4072d56fc06ff164706f3c24e069422f00687801a0658753f06131fe005c5625b056faaf2054dd67b054ae7b30525196404a71a25048e2fec048035d10438cc6d040fcedc03eb85bf039f3f1d0399f5db0353ea6703288a1202ef42ce02de617502c3196a02a5fa2e029327d4028cc10d028a23580284041e0242bcad021b65c801ef0ca801c0e2db01b2aed3019aea590197a598015e639d01421cbd01238b8a012099e400d5826900a7454a008b04cd000040a8
  | 7 => 0xfef701dafedffb9afedd3eadfecdb556feaa0721fe46541afe44e7abfe39c8a2fe098946fdcaea73fd88b208fd7ba72efd2a8b45fd25b5dffcdb5e37fcda36adfc9de6f3fc7814dafbbc529bfb3b9fc1fb212249fa77e68bfa5e794dfa5d5c53fa51dcaef9f5f02cf9e20a71f9dac064f9ae8aa8f99c2df2f97b771bf967475af948ea7cf926f61df8ef439ef8e7da07f86dcdfff831ff4bf7e98f12f7e1e837f7b6857bf77716f3f73a9c3bf72ccf94f728671cf71256b3f6fbc8b1f6c03b4bf6b41f15f65363daf60ca106f60aaae2f6024514f5de67fcf59fc929f4cf457bf4a6f958f496f2bcf469c8e8f409e291f4051cd4f3e44560f3e32875f3dc28b6f3887e70f3704f8df35c5409f33d2d9bf2f56093f2d11515f2a90792f2a115fdf272fdb9f26ee36df25e074df24cc541f246f311f20ecda8f20e2832f1e751e5f1d9110cf1c12861f16e84b1f15b708cf14510ccf0dfcebbf0a6f05af0a53094f07f8a77efeb5e06efe4dd70eeac187feeaba6b1ee3edcabedac3c59ed49749fed3f3aa0ed01e654ecf21c66eca78300ec858a53ec49abf5ebb1076ceb8dd0e1eb3b2f35eb282c58eaca3f49ea43c223ea3bc2b9e9ee7269e9e375cfe9e306e8e9af9b0ce985addae96411a0e8fc3755e8e7a17ee8e2456be8d79299e8a54b34e8776bdae8526ce2e84ff7c9e837c17de835b1ade826b105e80e77b6e7e180fae763b558e6eef25de6da4a1de6bb5bd5e5302de3e50526b1e4f7f511e4b6fbade45a6909e4159c31e3e5d7c3e3ac9157e33f3ef9e3026e47e2c19e4ee276202de261f06ce2470d59e2235199e182f26be148288ce147c03ae13a70ffe071c005e05839ade04d2312e008b068dfddd351df3fc7e5decee933dec98d20deaf28d3dea17002de18d05dde0df8baddfd3311ddc9ee8ddda56759dd7afef4dd6b5d29dd69a2c6dd6471fadd4968cadd25d327dcda0567dcc155dadc8bda63dc016702dbeb8b6bdb8c009adb829e87db8218d7db7e3ff5db529557db1f81cadaba6254da542950da4afee3d9f121d7d9c56f0dd9b05fe8d993d90cd98b1b8bd985bf78d950d8e0d8ca2b12d8575f85d84e4e53d8469ebbd82e550ed82d1863d8209410d7ef7177d7b05e6cd7a64fc3d79594c1d7597959d74dc7b9d72e5723d6deefa1d6cf872cd6c74a93d69a1be9d6668f58d62a4a08d5db4f06d5897374d5803365d54178f6d4f1875cd4d75343d47c4f2ad4500b64d42c0024d369be49d3482df8d315e8e8d2ea8766d2e91b7bd2a89d8fd290598bd278318bd2504947d2308497d1fe83a3d1dc8f44d1c9cc21d19a4dc3d16910e6d10520d2d0f0213ed0c9f5add059c009cf93965bcf7b2e79cf363bb8cf1690a6ce36f65dce0eedf5ce07dbc5cd8b65adcd64cfe7cd55121bccc4f800cc9d7ab2cc6f39fdcc0446a6cb834396cb219328cadfcea8cabdfa31cabb0b69ca276f44c90f62d3c8c40e1dc8b06ba2c85f6684c83b4537c817c512c7ca9532c785400dc7310691c6ce8753c6b24073c6b13d62c693af40c55d1c27c529f0d1c5144198c4ca272bc483447bc4666b4ec465a8fdc41a2adcc411e461c3646d06c2ebffcdc2ebcae9c2b4ad5ec27092cbc26d04cbc24b81f2c23c6583c2306b67c20ce31fc1d108e1c1c94c1dc16d6fbac16be4dec1377635c127ccb8c11581d6c0fcb85dc0c7830ac09dd11fc0709bb0c01cbd90bfcca8b9bfc1f8f3bf86c3bcbf77e8f0bf1f09a3be48349fbe09da67bdbda335bdb64bb9bdb0bd48bd99a4c3bd26a936bd24d741bcd024f0bc50c7bbbc2e25f7bc25b716bbfeb6e9bbef0992bbdd14dabbaab065bb7a8579bb563001bb292db6bacae951bac0a99fba8e4b06ba72adbaba0a0a76b9e0d7d2b9df1d6fb9d89a8bb9c49ebfb9bee373b954691bb92d3f73b86177e2b854b474b796d7a9b77f2647b74182a1b737593fb72754d6b7013877b6cb103cb6c391e1b6b0dc19b65020deb5f84406b5baf3dab4fb87ecb4db1c19b4a98c7db4960eb9b459d3a9b41c3c3ab36dc0ecb2b6dd17b2497233b244042fb22a4e72b229d196b1feee1db1ad7941b1997d75b12947d1b1175319b110756bb0f1c9d3b0e3ee35b0a451c0afabe674aead5474ae9b7b9fade81051adde8254ad3f7056acc0c71aacb7cdaaacaffacfac68fddbac5f1618ac4e2a72abf11af0abcca7c3abc75ef3abb09abdab5e36b6aafd87efaadf4001aa6818cca9eb336ea9bc8818a9730e50a92b4b94a8f8f459a8729202a7b29274a780c52aa744320fa720bc8ca6fec82da6e7eb99a6bff322a6bd74eca6b84c47a6b818d9a5fc8473a5c216d6a51e1c85a4b3b8b1a433f4cea3c5ca09a39c3da9a388f418a3751390a36d56cca2db80e4a2d9c681a2bcf02fa2b98c85a246b39da23cf782a1c01224a18264c5a17f105ca16b9202a1288c16a091865da04770b8a0212362a01ce0c79f7b94a49f617a769f0708b89eadf1989ea5e6109e8d2afd9e81fc619e1d05e59dba4e669dacd0419d2d6ac69d2051dd9c8191ea9c7e34079c79d5269c1814499be8486f9bc6d5209b4235829af9972f9ab05f9a9a9729489a8e6b3b9a8d28179a7f55109a2bc66299c22c11996d2194996101199929e3ff99184278991414f798c6426498c5ab4598c4502098af51cf9874a360983a75b0981394c997654b859752d9b7972b1427970b970f968c34d0965b2e1b963a19689532e818951285659495394d94044d9a940190ad93ce5921937724ee93408ae59278ef099222e5af920f0c0f91970ac790eb72ce90e4148c90b77d3e904cb28790463f528f9c388b8f516ba58f2387228f153e518f06cf288ec07ff28e9fc91b8e4cda0e8e0ef81e8e0691cb8db2aded8da64d758d4c933a8ccaf9288cc418b28ca6bb438ca15f308c9ed8e48c21611d8be5caca8bb9fecc8ba337d78b10b36d8a4791418a0a3cb489c60e9289c3018089bd9b0b88617f9b885c23888808c59287e83cb687cd7ab687c5bdf287a08f22878855d38775119587711741876bab1c8733e80a872dc3958711f3ab86dd937586a680e986505392861334fb8606271e85f3c44885d7e55184fc860684e974708417dd068399f5a283266f7482e3dccc82c83f8082402259823669988234af35822e7819821475398210074b81c0eb768168a1e280806f9f8067afc28067a47f803afc0e80365e518031023e7fb8b85e7f756dd87f313f387ea6b3427e8863a07e5627fa7e223eb67e06976b7de83c057dc588ba7d9661c77d607ab67c7b63307c3b33f77c2268d77bdfadd57bdb0bfd7b754c647b10b4627afb4e2a7ad0bc257a92808e7a547fe37995ca2c79475b9978ff012478e88c2578b7abfa788d8ef2785e34e6784cbeba783557b27826c0477821ad52779a722d77991eba773b06da76cac9c176973e5575a59b5c7595021c758cee7d75022551749b88c174890f72741012ad73f01c0a73eddf20732b4a3b7304831072d4b41d724d221d71a862c1719b80a07188000e716f05e770b8f10870a10ec470a08e1e7043d3ca7040e3f8700872de6fe57a5e6f6f50e36f5a9cd36ed767b96eaa11786e74add36dfd4f1e6de689096d7b78116d4ad2746cc22d306cb9e6c16cb48aae6ca721656bf8f6486bb455c26b7c49d16b6830fc6afa44f36ae14db26a82d07669f4e17c69e0ecc869c2911069a14d61691ef8b368e9b63668a8a8e268887e596818b28067c2a47d67bc684f67b70c3c67af4f786791a32f677ed69a674353b067236834671d79906703970066fb853166fb77d666af136a66387c296619529c66022c6165ef82a665e1cae965bed93d6595212c653f02ce64d6fa446464bf3264636d3a645db75f645bf588645a8db863ea8c3e634033ae63304c7e63127cf96281582862799b646188380461762c17611bd42a61197daa60a7959660a1aad560939b1d606fc5635ffd7eaa5f92cd855f69ca2a5f4165705f1827e05ef32ed25ee8477b5e8fab2e5e510c5b5dc7c0ab5db21f2d5d83b8845d39b5525cf5cc595cd1ab135cb4bf115c83c5065c4f8ec95b9cfce35b961cab5b6fa8f15b6103df5b248e825aa30bd35a9d01775a7c12145a5a53295982850359756586596a8bd7593e7cdc581051cd57eac70d57b2273f572a6d4956f55ae156c9fa8c56697ee65617a29c55ebd50a55bcd6425558973a553b1ef3552d26a35516fe075516eff7549c3af05490a5245476f2e354385410540fecd6538de5355386554c537b827b53214dde53136f8252f96d3852f5055552ed048c52944a1a5281e0df5277ea8952474a49519d9c19517d6ff4514a0916511ac62c51135b92510166da50ab7043507a82014f9ebc7e4f33253b4f265e9f4ef486684ef14a364ec185c84ea543234df9b4874de480904da7f14f4d9d4c534d5860714ceb11bf4cb94e734ca63b044ca378474c9e1c344be287ce4b99ae7c4b98ec2b4b88815b4ab34f4549d1dda94962ca304936663548dc4d0a48d88eca487e6835487b91cf486f2a5f47ddaba547c8da2947989ad44768682046fb3d554652470d4602e4224594735c453d1d95452d3f27452aabc7447598214431e2f8441fbe7f441efc8843c997b643987f624338699d4337c42743248e1342fc421542bf47de426d0b5d4264fd4f41dc1faa41921c784117218e40f7e1ed40e5701f40e320b840ca8ef4407d2ca3406521793f7cf5a83efb72f93ed0ffb13e27cfb53d96e4023d170c5b3d118eaf3cdea1383c9f8e5f3c82bae73c72f9533c63a5fe3c43c5263bd6a37e3b68a97b3b40843c3b24654a3b0d73a93a9f8e513a92c1ce3a13976539fdf48739f9332d39dd91d438e389ca38ba4ed53899659038650dc2385ac6bd382c71ab376d42e7376bd6a83765118936df29a23606554d35fcae6b35e097a235b3f785356bc2b8356bb748354792823517bef6349cdb993485cc76339fbc22336f3d63336ad58a32dda03e32d4581632715c2f324c9e1831b0c797319b5bfa318c78b03171c7b230d854b730c7f913306e4446306500b12fbc726a2fa105c32ebcc4f22eb408582e8f1c6e2e1b2ec72e13b9602ddb34032d88d63b2d853cdd2d82dbd02d5ec7b02d3cf0c92d2c8c0a2cfebfb72ceded372cc791852cb349252c9e047c2c4a81412c1f37252c1437272c049d292bed9d022bd935bd2bcd562c2b99a2382b47cc952b1abdcc2a1d6bf829b2de0d29b133cd29a47df029a146102956851828cfebb828a88e35287f8a06283949aa27fa88af279b9ac827728a6f275466902728c9ee270d1a7a26a9cf5a2663fb24265b8f40256da265253dd74525016ac024f3e2de24e5b87b24a04cc42463528d2412b77023c27bb82371ecd122b34874228036db2218635721c5b13021ab182d2191e63121312af62102dca620f6b7bd204058d31f46d7f71ee5047f1ebd92ca1e7eae101e6bfe8b1daccb1e1d82b8691d8075881d589b611d42811b1d05fc771cf1ccb61cda9c221c657e9c1c3831431c26dfc91ba2f44b1b3790c81b019c4f1af0ae181a8794791a8721c21a36bc661a0c5eab19da8b031959348619541be1185aa2861859cad71805506e17e5365a17c01a4616aabcb91662c58c163a1256159dcd1d156ef2e01555543e1543c6d1150ee03914d0416614a25e22141566de13d9fe7113c014c613ad90c4139412d31318150a12e7839412362c0d1233c798120fea5511c9620711c76d1411c3999e119a591d119922f11184f3301175fc471169ce1c115155e910cad8c3106a1d881043473b10333d6b1032085c10100faf0fc668f30fc1d2b80f94c2c90ec80eaf0e50452b0e47535c0dee8bf00dea05220d78f7c50d76f8ce0ce538000ce3beef0c8774be0c2723560bea70ea0bea45940b7a1fd90aee3ab40a89a5d70a7e051009fab78609c6098b09743a600973658709496d0609137f2508f8b3ea08c3052c08bbb9b3084f4f0007e4ee65079df171073e6e2f06c952870671756905d5453405c36aa60545d82f052768cb04d2544b04c88b1904a3362903f378b403be3b4103b2cdcf03851a24036b13650361a2cc033fae6d0312f10302cc7fb50269c861024ec4f302102620020c1e3f00d5826900d2158300996fab0009c442
  | 8 => 0xfe098946fdcaea73f2f56093f26ee36df20e2832e4b6fbade276202de071c005d7a64fc3d5803365d2e91b7bcd55121bc41a2adcc2ebcae9bd26a936b9c49ebfb954691bb41c3c3aafabe674ac5f1618aa6818cca8729202a6b84c47a36d56cca2db80e4a2b98c85963a196893ce592188617f9b885c238887a08f2283266f7481c0eb767c3b33f7779a722d7043d3ca5d83b8845aa30bd3593e7cdc51135b924d58607140e5701f3e27cfb53d96e4023899659036df29a235b3f7852e8f1c6e2d2c8c0a256da2652463528d1d807588150ee039141566de0dee8bf0
  | 9 => 0x593e7cdc
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x3301000005101000001212
  | 3 => 0x6472000007810000002031200007e20200006410000001331200004f33200002b10000000c31300000930100000831300000030200008e32300008932300000531200007d31300002bb1200002b10100005323100000033100002f31200004f23100002221300001631000003e23100004c32300004132300000d23200002b10200001920100002431000002c31300002b31200002732300002923000001d323000019323000014323
  | 4 => 0x33c1020002e8a21000051334000230342000319b320000483140000443340001bc1010001227020000383230002153310003191030002cc71000001334100001431300001133400000f33400000c31400033c10000030233200000231400001824000030a33000010e2420000972020000ff2410001093120000042400002d73420003272430002e333100019e30200015f1000000a92200001273020002e81000000721010002fd2430003682020000392040000ae2420002cc10000015f7310000a61000000a83400003076030000a6b0300023134100004224100019022300009a3020001bc1020000873020000d93340000a660300001e2320000a610100001a24200017e2230000bc32400024c2430000513020000721000002272430002ce7100000823200004502040000483030000c73310001af3320000bc20100030773100015f1020001f123200005731000004c3230000ad3010002e873000000230300003732300007b3210000063100000183120001bc2320003373130002ce7300001b624300000031200025f2400000512100000472100001a122400019c2430004152310001232200002622210001bc10300017930200002c32000023124000001d33200006f31400001821000015f2320000f930100005d33000013b2040000332010000f93420001bca020001fd2300001221010000f93020001bc63200015f10300000321200000d2100000e031000011324300026132300025f3230000f934100007271300015f7210002313230001ce2400000a610200033430300015f10100006a30200015f6320000413010000532210000192310000721030001df33400019a32000007f2430000113100000752320000d93140001ce32300001634200001434200010b30200015f00000001634100002a2320001953140001227310000ff24300012b32000018b3340001227010000e824200017a32300017931400002420300005432000044d2400002cc31000016d31400012210000015621200023324000004c2310000012310001221030000b221200013b3230000a67320001273140001153340000933100002ccb100000232430000372030000ee22000023334100006032000002f2020000a610300005631200020c3200000872410000c33340000562130000aa33400017633000016733100009c32300009a334000122b020000923340000b324000008733400000832000007132300000034000006c3140001e630200005e32400005c33400007d240
  | 5 => 0x5192140000943450001503500006942530005ac10000004071400008d3140000c020300068d2420004c8242000054202000593b420002a020500048635000007e34500003d2210004be2310006842210007c6205000076334000234a3000051c3500003321010005a3721000510a020000181040005d235300038535100033e3140004eb21400006433400000f34000053d301000060331000130730000615b2300005c32300065f2140005f820200059310400025920400054c7200006532540006151000003bb3010000503140000a23150002132420001062020005d230300064925400048fb120004327120000433150000ab20200002d3340005d710000052eb420000c434000016573000054d63000036b6140003fb60300002d30100055933000032210100002530400006810300002233100031932500045225200054d1040000f935000054c10200030f3150000ec35000008b3120005d51000001601000006062250001e52420001526340001052400006032540005653210007ae20500011c20300052e104000322a4200000732400037b3130005f02410006ac2040000723400005eb2150000123420004242510001707300002b83250000df2410002ba3210005ab10000026a2510000612010002b031400013063400052e3310002fcb2000079b7400004b12320005937310001af2510001ad2130004577210005cb2250001a42410000406120001a22410001216340002f47400001c81000003cd7120001ac1000002146100000612500000a523000082b20200051934200024a34100000e3100004843500005e13500005a42540003ab34100033d3010005a025400000731400054db420004ce100000748620000498b4300006873200054d73100037932300054c73000025b2150000362500002712310001b435000043510300058a2320004c51040004eb34200054c1000001a334200060e6040005802430001522310002a433000067831200036ba130007553130002f83150000772400000323300000b16010001acb040000d834200014724300024632300049810400074430100043c2320002e331200022e21500043a3510004ce72100048f10300021410000013c2420003a024100017534000039524300007a24000000b3030003d220400022d31300053c25400079f23100049210100050c100000432b4300052c22400038721300012e2410001bd2300006da6300004881000004ae2320001e910100001b2010000f024100007a3410000f3a400002fc7200000893210000152120000e93400003cd1030000c32250000f62200002ba2020001553030000c134000050d2540004bf3520004c5b410000773420000686340001fb3250000703200000e52430004b53510004c57300004321040003562140003133120004bd23000015e6300004c91000007ba32300045a3410008a3b010004c51000003cf2400007af3340003fbb420001ac6040002f47120002c73230001da23100033264000005b3410005d764200004c62400015ba210001be2040004121040001ce3130000c02140003332040001acb030004981000001b63300004931000001b02050001d431500048f1000006a73030004ca2540000ec3400003fb1040003cdb120007703130000353400004b834000039e2320004b625300041335100009e2310000d323000009223100016322000018b32500004c7240001e9a420001503400003b0b4300048f10100078d2500003fe34100049424300015b1000006ff2210001753300005936340000382040002fd2130002d32420001553500001521000003cd101000031230000332a10000332a4000048125200040cb3100029334100047c25400047b2540000b435000033210200072a3130001643020000612530006307400003b01040001211000003d234100045222100066b2050000582430007133130004232050008a3701000412b410002e320200054d63400045424300008224000002e24100036bb2300022361400060e74100044724300041210000006810200003924300019a3400003ab34200014a1020000302410002f41030004352430002347100002ba2030000252500002146310003fb10100042921300060e1030002323010000872100001e97200006c73500002502400001571000000187020003ee10000006123000002a2030005d57400003e02050002263410000ef340000322b430000f934000000b24000040a24100005c7010000ec3300004062540000532500008743400002382420001093150005d71030003f824300002c340000160b040000f210000069f3130003227020000181020004133500000cf3240002f4b120003221040000223300003703020003df2540002102400003b01000002efb420000e43050004351040001433200003d525200019c32000054924000038b31200058820400047f2040002ff7200000c72530003cd2430003cc2540003e73050003c82540003c72410003fb6040002ff1040003c12540005ab7100000132500003bf2540003be2540002f41010004c57200003343410002ef1040001db21000065932400009b3200000a223100008d3040004fb24000009d24200008b30200036b10000052f3400001ac7130003992540003962250001153200000d830200039125400050924000053e7300000e71000002ef33100071e351000295b4300038324200050f24200087824000002434000037d22400004c1000003782540001803120001c02400001576040003cd1040006593040000401000004ce63000036a25400053e7200005cf2240003a42120002957020006073130004eb2310001157200001433500001062400000503040004b624100019c24200035d2530002951040002ba3310003592420000df31300013760400034f24300009f3130004e2b0300034d2420001962400002ffb4100004030100034025400079b7100005df32400003c2100002ff10000033622400033223200029334200033024100000020100015b10200053e5000000262100004c9710000165b200003d31000002ef10100060b3040002c93520003172530003142530004c97200000192310002efa4000030d25100000620100048d24200040cb340003062540000e761400070134000013a1010002fc2430004987100002f424300015b6240002a63500004762400002f22240002f12240000073150003221000005d71040004927200000052010000672500001e52410002e125100058c3310000883300000e92300003fd2520003d363200012f2400002db2340006dd34000048874100058131400045a3400000e773000013633000011424100033210300066035100024424200028723000016831000013a6140002c62430001b12320002c32540006813030003cda030002be24300048810300021734100003c3120002b3254000152a240002ae25400029d3040002a92250002ea3400004577400004ff2210001ac71200018e2100003b071000002332100002924000066b2040002fc10400002232000015b6210003cd64300053633400017c2310002f41040002922530000062050005aca4000004c72000028b24100052d31400023235100027f22400027e21400027c243000130a14000018b020000c321200026b2430000b11000002672540002662430002642140001ac10100019830100025d254000170b420004127300002572410002231020001472100008ab32000004c614000137a4300024e24300040c74000015b713000249254000165b1300036b7100001c53410003a920200024225400004063400015eb42000214102000488104000157b430007543020002c934200060e1000005f624100009425300023725300003730100012d23100014ab1300005c7230002332430000b160300017010400009c2130007953050000ef35000040c7300004351010001651010002a633000001860400043510000015e10400015b1010001b72120003d374100014a642000157104000219253000184351000040b010001082320002132530001803130001521010001f32410001217120002112430002141010000123340004b433400014a1010002082410002012520001607030000ea2400002f473000001b2200005d5710000115b430001b72030001f824300033263200006923000068c2430000b1a130001593410000073210003cc3030001af3120001eb24100019f3510001ff10000004c62300051c3400001c86300001983510001211010000b16040000f3b430000f2b130000c82310001433210001e02430001df23400015d2510001151040001d825400000e3400002f4100000018b320002fc6430004886040001cf2340001363510002f46430001377310001c92420002323410001cf3240001642030001c32140001c22430000773210002d33520007fd2200001707310000a12320000f31040000f2101000170101000701330000018b030007ae2040001a52340006b025000041334000019e24100079530400015e73100019d25400016510200033261000005c60400016010300015e1010000b1b420001023520003d31040001972340000f534000019324300019224300011f2420000f935100066034100018f2140005d764000018a2430006dd33000060eb040000e935100017f25300017d22400038b3020001732530000de33100016f24300016b25300005e2100001023120000b11040001843500001fb3050001371010002e324000012173200005c1000000c13510001211020000df24300014c251000008330000214a31000115b2000011510200014424300005cb230002ef7310003320000000f734000078610000013b2540007ae2030001392530002fc320000021232000040712000223b1400012c25400012b2140002f41020001282410000f31010000ed2400005267030005ae2320001232540002ef1020000e71020003b531400005c10200000421000010d2430002fc00000010c2540001363500002f40000001022430001012430007232020000c13500003963140005f63400000fd2210008191000000401010002fc1020003d31030001376310000202200000e22420000dd2420003763140001c863400008b35200005834000003c34200005b2420000c32530002893020002ef1030005b23400007d810000088d3300003403130006d02020000ac2530000a924300009a3030000352410000687300000a425200015d25000015b62000059373000006810000009c2420003fb1000004d424000023473100005c1010001706340007d72250006af3200000072200004bd20400043d24000022374200004c72300012d31200007923400015e10000012632000015e63400004c103000074223000214742000170a3100023410200007024300004010200006b24300063d60200010330500006925400006625400014a6410002f431200048f71000079a2150001ff71200022371200012e22100009a240000057224000056221000819b430000542430000f270200066b20300004d25400004b2250000181010000462120000452140001e97400000442320001ff10300060ea210000372540000342340006dc23000003225400002e2320002231010000282540001c720200015b6140003193240001c863100081064100015261400030f3140003cda0400012a24000001f23200001e24300001d24300082d3400004d42050000bf2040002341030005453050003a42520001ac74200000c2150000092540000082140008743500002231040000032420001c810200011f3400002b92500000e7b140002141040000c02040002146300004572320003d363400048d20400059924000060f3150005653310001ac103000137b43000223a4300055933100070e22400037b2510000122420005abb1300025f34500025d331000223a030001ff1010001c80000007f034000067835200024a33400040ca210008576300000eb20400016574200000e3500002722510000cf25200015263200007c23200015b74300008f2500001577210001e910400076ab420000d83400001e96310001701020007866200000687310004132430001651030001e9a120000b2251000652351000630a1300035424000015e1020001d42400000f370100015710300076a63000013063100013a74200013774100005222100014a10300076a1040005d56310003f42420006293500000472320000432320000aa3240000186320001ac10400054530400003e23100003d24300006810100003a23100056b2410001fb33400011571200013a1030001520000001383020001371030001301020000252030001377010004927100002603510003cf2430004053400005a56400000406130002e324100054024000067c3130001151030000f37210000f274200001723200005cb040001db33400004cb14000012221000234a400001300000000e77420001d4334000766301000040b340001651040001cc3140000502500002c525100000121000015b1040001371000001c73150001571020000f31030001150000001521040002efb310000f21030005e13400005ab713000152630000137a030005c134000015b2210001ab3240000e771200031335200014a740000615b130000b92040005bb34100019c334000018b040007133520005a51000001d42500000f300000013a10400050f34100003f2020006772030000f310000013710400024a3510007ad22400054e3400001301040000406140000e700000018531300079b1010003e3250000223b03000752b420005d5641000023314000748b410001da3150002e4351000432a020001c81030001713150004351020004053500000e71010007283300001151010000b11020005043050003c331400008120400079d3300005cc2030000b23100000a23100001603240002d332100015831400067ab43000214a020004c91010006c66040001363400003342430000f31020005c42130000f21040000687400006932030000b10000002c72210000ee3400003252430000e71040002efa300005d2225000115a4000005c74100074f243000510a0100067a10400018c2500008902100001383150001353140001701030004ae30100004c7430005d5a410000ce24000019f34100069534100067633000004074200008531000005c10300015e10300067a6140001143340007133030001521030006ec1000000f7350000625b4300014a1040007192140000b11030000680000001073240002a024000004c7130001de24000014a10000005c0000000407320000187410002872040006fe2430002443410002ec22300014a7300001592040002c525400013010300004c0000004986210000e03340004502200006251040000dc3240000400000004f13410001211030000181030000cf33400012e32500004c1010000bb3500000187010003ca325000115b410006d52410002452040001a33520000c63450000401030000681040000c133400055621300052e6040000bb32400088820400005c1040000180000005362500000af32400067a10000048c250000170b010000a834200010931000004c10400039f31500004c6200001753500000181000005acb430000ce25000009a313000040104
  | 6 => 0x1c101000247b4300001b10400007122300006b103000185340000154a4200025ab130001d061500004c32400007330400004a312000072b10000073b200001252310002cca310000453140001f53040000ed2200000413410000fd724000040345000032b100000c36200002a8b2300003f3420001c8b0200003e334000308b4000030210000007db30000076a4300031f2540000611040000e063400011c2530002d4e4000031b253000061b520000f5b32000399b300000dd350000247b130002d4e2000015fb13000032b500001df3410002e4a400002b8241000135b5100008e2520000353340001182430003122340002f325000018aa01000262100000132b5000031124300004825000030f2510000736030002e5304000279605000247b04000032a4000037925000024da040003997500002e47030000031050001f1b42000307264000266f4300000363000010c2520000e2b310000102040001efb410003032410000ad23000010072300036373000020d204000032100000300254000105a5100004c1050002384030002fd26500024f204000003a01000049103000084a510002d060400004cb210002743040001d0a41000203a0200043a2300001b8b30000135721000399b40000238404000058a430002f421400003c10300025a10400003b10400003bb5000018a1000000193240000453040001dd6200001fe3600002ec2230002d410000024fa040001bf34100000f3020001b8b5000027db4200009021000036b5000001ac6120000a8205000076a500000321040000b86420000f724200001b1000001b0b5100001c60200004e3500001b9352000228a040000623200000b364100029e3500001ae2400000af6340001f61010002df2240000ba3400003db3200000093310000c3b4200005a25100002910300025731300027de3200024710300027d63000004cb5000028725000002a3300001c66400000e0b500000cd226000002323000262b5300027d10400023e1020000c722300019424000001231200022a303000105a4100001c10400019e35100001b10300001cb5100036be030002ce26500025eb2300034eb050000bc23000025db5200027d50300007da310001915010001da2140001f110000031a63000025ab230001d03120000d6a51000435313000058a510002453050001ebb3200006a250000028220000238e100002661040002f41010001dd7120002311020000c72500001ec10100004b24100000d2150000dd2100002621050002ac2400002281030001c870200026650200027df3000022a3050003daa020000ae2260001cd22400011120200006ba3000036834000013562100006124000024fb520002497120000c3723000260205000191f130000616210000a52310002bb2140001ebb420000a521200025d105000331a410000893500001327400001f8b020001ebb5200027de41000100b520002b82420000b370300000310300025a102000247b140002332210001efb010001c6100000262a2100001cb500000dc24000043a260000132b300000342400001f66140001f16040000b72100002262030001aab3100007d6340003b81000000be25300003536000013210000030c30400019a3400001e7501000156a210001dc2310000bb252000002303000285603000266e300001dbb310002aa100000238b420000b52530001e74040001dd6500001dbb51000266e400000f5b520002aa24300024f10500033f3040002a921400010a30300007362500036be0400013131600007a3500002091030000aa253000073724000182101000003a420003b31010002281000001733040000e13040000a52530003712050000af1000001b834000036be0200006b634000029731000391303000061b4000019c312000238e3200038830300019161400000b20500005b2130000c372000000f23000036662000009f252000071303000229b23000228b5200027d73100023e10500015b10000024d6050000c730300003260200017db410000e2b5100023810400024f3410000616420001f8103000238f4100009824200029425300022d3130000162410001d52030002782500001efa0400015461200032a65300032964300023724000029026500006c2100002385030000ea304000266b410000737250001c8b03000135a510002ff20300026672000028a22500023110500028ea03000163f100001f16050001acb310001eb10200022e10500026272000026610000022910200022810500040e25000008925300017d1010001e7f430000882400002822140001dda500003a6230000247b0300021631300018420500025e740000209b5200004c65100024fa0100002a2300001093060001f23040000496340002aa10400037330300001c61200025e1000003302050001acb410000fd3020001dd1030002286050001acb51000238e4000015fb530000c3b520002752540001db10100000373100025910000003c6350001ffb2300003b6400003997400002712430001827320001aab210000b86050002f410000002a23200035d20300000360100012064100010010000024f605000072723000135b410001bf20500044125000024f7310001f6b24000032645000072a5000006825000020910500015f6050001df3020002ef20500024f10100018aa020002602250003f9350000266e100000bf2020001f1b530002672030002173500003492050001c81040001efb5200006a2530000df30400024710200023eb510000472300000296350001d0a520001ff1020001ebb53000281330000141610000100a510001e7b4200025a25400025b71200006424000016a3400002e83040001566400002387300001233050001be1030000622420000d1a2100004b215000255252000135b4200034e10000007d60200013571000039b36000023810000001c6410000e430600028321300001b6340002ba3400001eb6400001f11050002522250002512530001ddb12000250243000296620000061a4200005b254000163f410001a120300027df320001ef105000191e1300001c3400001113410001ec1050003fa1000003026100001eb1050000a53120001f16230001e710400015672300030e2050002d53040002462610000532410000243020001ac1010002442420001ef6120000ab20500004f2240000772400001d0b120003ea340000072a400001402250003be30300028c3600001e74010000afb4000023d25400007da500002aea4100009b2050000d030600013332300007db310000472230001991010001dd1010003a62600003fb2400001eba420001c8b130001db105000154b3100036bf020000036350003e836000003c2320003b4b20000313203000061b420001aab5100003925200006a23000004a30200023225400023f2400000b52040003b8a4100021425000040a2500001beb5200025a10500042c20500003ba400002d82050001357230002006040001e7e3000022c24200006bb3000027f20500015fb0400022a25200018a1010002282430001dba310001b8b53000154b510001e7e40000163404000072b5200019e231000120b5100014d2400000a62050000e0a3000002b25200021f25400001621500039910000021d2250000c435000009e3030001b0b53000028253000100b0200024d104000135b310001acb530001f8b120003997300002ab2050001aab520001771010002aa6430001be10500018c23200027de400000fd72500019fb5200013523100041f3040002122520002b52500001b810500019bb5200003bb400000892310003291050001f61000001a932400011d35000015a2050002aa62500013cb010001b72500000f5b420000d33410003f62050001635010000f56200000a025000020a26100001ca410002cc63000027d6340001ec7400001eb7410001b010500000d21000020625400000a2120002052340001ec1000001ac1050001bf3510002042510003a13500002032430003f77200001aa1050001e71000000542100000b66050002012510001e7e21000163f420001f1a0200018ab530001b834100019f10500024862000000821300033aa210001dbb5200019b1050001242500001b87400001991020000fe20500005a2200001f921300022910100020974100015b1040001f8243000182b320001db7300003c07030001693050001591020001f52650002d47100001aca41000262625000061a5000017db530001db1000001541010003f110000031526000000024100018a64000029525000009525000001cb410001261000003cb2030001ee2530003333130001ed22500025d63500018d242000366e030001d07400001ea22500027d5000001201010001dba2100023363000018a1050000b3a400001e93400000732200003683500001d010000007130200027620600032d34200010f2500001411030001e322300013f10200006521500010c2310000e0a5000013562300013561000013c1030004272500001bf3210000eb3040000fd100000100a0200007330500004225000017d1050003993500000003030001dd24300018aa4100017710500024f6350001da224000249a4100031b3140001d9241000163b4300012571000030c3600003183240003163240002633050001d72540002031040001d62520001d522400015fb1400012c1040000fd62100033a1040001d426400015bb5300039d2500000b8b400001b8101000156b230000327030001ce254000154b53000247b050001f81040001b072000004c6500000611000000353400001c924300001520100003c1010001393500001637100001c82540000fd6040001c72650001ac7400001b01000001aa73000004c3040003132500001631040001e7f010001ac10000025b61500032910200003cb040001aaa2100007d7100001aa10000019f731000132b4000015f1010000b3702000141b520002036210000be31200023871000003920500019f1010001bd25400015b105000047220000061a2100042a3600000452200001e230400024d6430003c67400001bb24300015910500015f634000135720000061a5100013bb520002296420002157300001541050000d1b41000116303000135b230000c53500000453060000b6a020001b42540001b323400001cb1000007f3040001dd104000132b5200020120500024961500031c3050001af2540002d2a02000029b040000753510001ae253000032b4000012cb530001ffa21000141105000105102000163e200001ab2510001a825100013f1050000272050001193500001a72420001a62420000b87050001827400001a42520000d1b51000163e4000013c1020001a22520001a121600019150200004f20500013b10500017d74000018210000019d2540000cb23200017da510002667300001992410001982650000a331000024da030001351020001c333000017d1000000fd60500006334100022220600039421000019522500007db40000120b530001912320001321050002aa1050001c81050000c72030001ac74200013e1000000f810200004c70300001930400042e34000018f25400012c105000032b030000fd6030001eba5200024f2300001ff64200025230400006130200001c7100000362050000e06020002621030000b8240000185242000072b4200014b2210000d3205000179240000073b210000031000000173010000ae202000132a4000018124100007d61000024f63000007372100012010500017c25200021120500023eb020001327210000a524200021025000016310000024f7410001792410001f8b050000f5221000159b50000176254000228a030001c563000015f102000175214000100b5300004ca500001722650000172030001eb6450000a72040000fdb5300015674100033a1000001672400000893300003a0b400000b862100016e2530000d610300015610100001ca100002036430001541000000e723200016a2530001713030000d11010001682420001991040003bc25000024f10200011d35100016724100006c31200000230600016524100024d1020001006400000323100001911030002a631400013c6050001051050001db63500002f35100015d31300009720400016124100011635200010010500024770200002d20400019fa50000366f0400007da400000fd10500025a10100013b7300001e935000013235000007371400011135100015c25100025a10000015b2140001357400000d322100010062300015924200015825400008525000015523400000e3010001d5204000132731000135100000366f0100005b3230002621040000e0b520000f81050001561000000ce24200029532300013210100042520500029431400014f2430000f51050000b61030000e0b3000014b2540003a823000001c6100001482240002903140003f52100001c6642000120a5100014526100033a642000209b0300028d3140001e06540001771030003952500001267200002f2360000003a510003e8340000143223000120b410001dd6430001412430000d6b5200013c1000002291030001597310000c322100013e2540003042500000b8a2100013c2430000d1b54000366f030003a0b500000832030000c13040003ea3500003993400001207400000736230000e210500001ca500000e0105000120a41000146304000136252000191f120001201000003d32400001d86130002a6304000134243000392360000004310000073b040002385000000b022000012f235000059202000058710000191f4300012d23100012b2540000c3b530000d17200000d61050003d01000000e73620001ac64500012a25400024964000004c7240000737040001272350001c66530001242030002d32040003542420000d110500017520400035920300015b10100019f63500031e610000159104000105b5000012524200012732500003d3500001996320001ac7200000b8b510003722400000b6b120001232520001f67500000fd7030000b3b5300000a2100000afb5100011e2140001ef63000020310200010074100011c2140000841030000232100001ff10300011b2540000fd72100011a25300041b35000014b3400000c31050000d335100011926400002c3040000fd101000061623000118251000191b140000491000001172540001e773000012c10100013f10400013e1050000ce3620000c362300011325400013c1040000f5b50000301230000229105000374203000366e010001102540000b810500027df400000f57310000b610100010e2540000b310500007610300003a2020000af1050002523140000f510100010826300007da410001062210001db7400000233400001996410003d5e0200010523200010425400017762500004c10000007e24300022c2140001916320000ff265000204240000126a210000fe2150000ce302000307205000132a500000e27300000e073100002b2310000fc2430001e01030001261010001bf2400001d07500000fb2510001323300001beb030000fa2540001dd1020000d33210003453400000e010100012510400003b6030000752310003f1b030000af7120003b71000000722210000262500000f72530000022000001566030000afb300000f3214000156a400000f121500031f23100001221200028c3400000a12050000ef212000061b500002031050003e92040003a07400000581030001ff10500007db5100019822000029a3600000d11000000ea2240002222050001dd0000003993300001e75000000e82410000632310003d5f02000076b520001c83020001596350001b8741000073b1400015664200024db5100030f340000072b5300015fb050000e32650000e122500008410500028320300024f604000191f040001e01000000c37410000de2540000dd25400005b210000100a420000c310100010510300009834000014463500001c61300007d1050000213100001001020000d624300004c60400038c2050000d42340003813020001b810300013f6350000b87430000d225400019f74100024da43000124202000061b530000b37420000761050000af7320000b81030000731010000721050000ce2430000b31020003712040000a436000013eb010000cc2240000af10200015ba500000cb25400015b61400002f3010000ca2120001c81000000f81030000e824000015964200007262300006b1050001326350000c62230003b3100000224205000058b5200003d2300000c42640000616400002ea3400000c225400007d7120003403500000c63130000c025200014825000042c204000061105000125a310000be2640001d42500000332100001266250000bc25400004cb240000d110200018275000002820400012563100001b10100002f2310000b725200013e6540000b6243000191e140000b521400002e21000013325200007262000017d7200002f23500000ae2630000c374000002a2310001c61010003a13400002151030001393300000ab25100005810500003bb530000c03040000a92410000263040000a72530002462060000dd34000002e3200000a62510000633510001292500001ee31400016b33000025524000041310000015c350000032712000186101000132b210000d6104000084b5000019100000007da510000a221200007e3040000a0251000228b51000032b1300004c1020001b810400009d25200009c25100001520400015a24000009b25100009a2520003233500001ff10400009825300007db5000019110100007120300015c340000095251000215a420000563500003f620400000310200003b10500000c20300007d73200009322500009225400012564200042920300018600000006124200001221000007d10200031734000009025400008f22400008d22500010064500000f23200007372300003210100012561500019f1040002ed25000011933000001cb5300001bb52000203a4300008f31400007310300007210100014534000000520100036c2030001567510000327020000862540001ff1000001cb3340001f532400015474000006b73200003d3510000b610400040f2030000842430001e42240000832140001911040000fda210001b8b4000006b10200007f2650000013040001a82050000f56350001dd25000015f70200030b25000015b1030000617410001e7b010001e010200036bf0400027de3000007c2610000b860300015610300012cb0400007b21200000020100036225000001c10500006110100000024000024625000007924200010563200001b1050001827100001861020001ba3130001b8a4000003b2400003a734000007523200007426400001a24000007020500013575000006f25200006e2210001b433100014410200004e3600000f734100006d2420000a43400001efa0100013274100002223000006c25400008410100006a26400013f10100013e1030000692540000682320001e0a540000672150000ec24100003c60400006624100021336000016350000015f10000004c7530000642530000632320001fc2510001d8a540001c6104000062253000285a5100004c1030003a82500001c571000005c30400006024300005f2140000df25000026020600005e25400014400000007d61200003b742000061a4000007610000005d2620002f234000024f70500001621200013e000000032a5000007924000008410400012072000003b1020000bc21000005921200029a35000001c2410000572540001b81020001032300003322060000562210000296040002752230000327420004337200001991000001261030000c364500005325300024f7020000512430000502250001c6a5300003210200004f2150001812040001c5a5400015b10200022420300004e23200032910000004d224000413b520003c33030001561050000b6a0100004b25200001125000004a2540000d66430000482640000472540000c37010000462250000442240002652430000432120000e43210000422640000412650001a1206000141a5000032120600004021600018420300019f10300003f25100005f20400013275000003e26500001720200004120300003a22100003926400004431400024f7040001441040000fb3400000cf30400006220100001c74200017331400030b20400003722400027df0200017231300005810100035e225000366e2000003621500003525100013e10100025ba12000285a410000fd741000366f2000001c1020000342510000be2510000bb2500003de3250004131050000312240003c330500002f23200002d21400021563500002c22400002b2640001ae26000034420400018a10400036b1000001f86120001321040000f57410000e73400000282140000272640000fd1030001c424100005810400000b2400002b52060000a535200002525400002325300002221500034821500015f31400020310000001f25200001e25200037ab1300009e2500003c131500001d214000126104000058b100001942600001a32060000d32400001583130000f810100015632300012510500000923000009824100006170300001825300004910200007522100015031400007533200001723200001625200017c301000186a4300001522400001426500001325100036640200003c10400014631400036b40400036b6030000c133000004e3400002291000002d4f1000025ba5200008320400001834000000e25400036640400024f60200000d22500000925400001e3210001ef6340000082540000072540000062030000d173000000522100024b23000029520600000324200000225400000122400008a3030000002520001922520003b7b2300029a3400000291040000d610200012f31400022eb400001f1b020003b4b53000156104000073b05000248a5100028c35000006b635000238e210000846430002d450100021a24200000f3100001efb310000553010001273140000fd1040003bbe320003b4b5000013333100031a6200000a8240000366a03000061645000144103000154b0200018aa520000b520500043c3400003f9360000061723000419100000163f4300036bf430000d60000000b371200015ba1400017e2510003b710200001cb400001566210000b86400002d4e130000af7420000f57200000c3103000366f430003a0b53000076643000331b4300036b60400015fb030003b4105000061a4100007262100002962100033bb020001ba312000331b13000399b23000249b13000352a300003e6100000132730000191f020001c664100013510400041960300023362000031ab3200013210300020525000007db4100000f3300001a020400006234100025ba020000b31030000af1010002a9350000141a4300032733000004c70400004c65200010e31300002f2210001f172300013ea5400002f3320000496350001f661000000310400005b25200003ca320001b86240001083150001ef7120002352500002133500003a0105000163e1300031ab420001261020001882040000a533100013562000003c63200001836000039710100003b64500027d10000012510300007e2040003c01000002b43050001033230000262430002432020001a92240000533400000242320001e7a41000238f3100012010400002121000007370500004c250000058643000132340000399b500001aa63400036bb4200005b2210001b81000000326410003a03400003eb2640003bbe40000072720000163f30000366b410000f621000025ea4100013322100041e33000019b63400007c350000266f1000027da410001dc2420001c4215000125a420000496200000fd62300018610000040460300004cb040002cca01000366e2100030210100007d74200025eb3100033110300017231200036b10400043c36000001c6450001d02430001d061000001b6350003b4b3000038131200002430300007d70200036610400001c71300007375300007274100002b35100004f20400003c62500010930400009b2400000b31010000fd1020003263040000af1040001a5205000163e430000323030003bbf3000001c70200036650200007d10100025e10100006b7420000d1a310002c32050002d2b320003527020000e01000001e7a3100013574100039a6030002d21000002ccb2100031a1020000761020002b92040003cf2030001033500001bea5100001ca400000731040000721030000192600003a010000006172100036bf030000737030000ce31500017633000036be310000713230003b933000042231000006b1000000cb3130002d2b5200036be41000192226000132a300001f1b5200024fa410002ccb3100012024100039a2400003f93400000c732400004c6030003b4a200002ccb5100024fa510001efb510001567030003bbf010000073100002d4b130001663040002042050000730000000720000004323400000e010300037a604000061103000163e100000c03140001e7f410000782030002d4f2100019f100000238f100002d26040002bb20400006b00000001cb3000031a72000019c25300039e10000000a21500004c7130000731000003543400000a934000017e2160001b0613000058102000213340000325b54000156645000238e310003971000000ae3150000043030002d4e100001d0b420003ea36000003b702000182b410000fd70500015fa0300000364200014b35000027de020001ac7120001bea4100007d10400007360400014463400004c10400024f33100016d22500031c32400004910100017db3100004820300031c3040000327520000d030300032d25000000e2020000d320200032571000005d2500000e0a4000007310500007210400003b103000385252000308b530003251050000973120000d1610000366e040002cca0400031e1050000f625100029f20400035925000013564500006b104000302b54000238f210002d210200017db510002d4f2400003ba500001eba020001326340000afa400001762210002a8b130000b810400004900000003210300019fa400002cc101000352b5000005b321000072a4200036f2420002772060000af1030002d260500026c2040003c67300002f4b2300003c00000001c7120002db30500001c1000000013300003692530002e41000000b3b400001dd6100000616030000291020001266240003081050002713600003a0b3000012563500036324200025eb5100007f3240000afa50000156605000302105000032000000249b5300015f7340000d1b310000b6a430001ec71000015624000001c10300002220500001b1020001d01010002f41020002791000000290000001257300002b52040001eb1000001e7f2100001ca510001422050001b230400020360500007331400005020600017d71000004910400019fa30000154a5200004320500007033400006e3450000d1a5200017da4100004c7210002d4b230000b72150000a43500002d2b5300024fa300003492150002f635000003c10500024fb3000025a723000233b5200001c0000003d064200001b0000001cb31400003c6310002ccb5200031e6140000683140002a81040000b810000007734000027d403000325b510002903040001eba510000b8a4000027d4040002c12300000321050000736240003042520000fd624000279604000003a310001043300001ab2050000fd72300007d1030003251000001352420002d210500026640200031e10000002910500029520400013325400036310400030a6030001e7e010003bbe010002cc10500030e26000026640400024b25000037f30200039b304000073102000266f21000188304000084a4300000300000028e1020003d0613000100b42
  | 7 => 0xeb50000021b62000030b0600001440200001b40200000fe10000027603000014500000002b20000008b40000022e3100001b404000021b60000009713000003a43000022e20000000a2100001a504000013502000028100000003f5200002bb40000034640000014e02000012f3000000340300000af5000001fb63000014f04000021106000013e3500000210400001eb2300001db2300001ca30000025100000001104000028603000022e4000002010600000ab31000013402000031b51000004b50000018604000027f0300002024000001c101000012e43000031612000031b4000002e703000014e1500000f40400000ff42000013f40000003e0200001f10600000261000001660500000171300001bf4300000171500001440500000d605000001a5300002310000001a403000010f40000007625000027f4000001520400000ae20000010e4300000ba5000000ff3000000010400001a405000008a20000030706000003a5000001c304000003504000009605000014e14000017b21000026603000022e5000000bf30000011a4000000960300000a712000013e54000025603000007b21000000a5100002eb03000016100000011b3000001cb62000013404000006b41000014505000009242000021b2000003370400002b71200002b61500001bb41000002a6200002370300000fe12000003e5200002c303000022f3000001240000001a102000019104000011100000003e1300001af5400001c70200003510000000ba40000001740000018103000027e5000001e60300001c10600001be2100002ba40000012e2500000af3000002bb3000001b10400001050000001350400000024000001e24000001710100000671200001b502000014b02000010e2500000b40300001610400000bf3200000bf50000013b21000014f1000001fa04000005b1000002bb20000022f2000001f10000003010000000760300001ab51000019b6300000fe3000001d10000001be30000009b41000013b31000002b50000005b40000014e04000013b5100001be4000000af1000000ab51000002b2100000ff2000001510400000f501000005a40000012e5400001ae0200002862600001ae31000004b3000003070500001340300001c604000035a5000000fe35000013405000012404000020a60000017b6300001a10500001910600000264500001810600000164600001af3000000f401000016b6300000ff10000014103000004b60000014f15000010e5400001a503000004a3000000bf41000012e5300001cb6000000970500000be43000020a3000000be1200001660400001af1200001b720000000602000022f10000015100000033b5000001b100000017106000002b42000022610000011b60000005603000016106000010e53000015b6300001af32000014f4200000af4200000064200001af52000006b6100000ae41000012504000002a3100000910000001da04000013101000013f5400000bf1000002ba61000024a31000015604000004a40000026621000014b12000003f0400001510600000f50000001860500003410000000cb50000019b60000034a4000000272300002ba5000000fe5400002362600001cb0100000b50100000124100000020500001240200001af10000027f20000011b2100001ea05000012405000021616000012f20000013b52000015b5000001a50200000f400000014f2300000b401000009606000024615000030303000007b2000000a502000013e3200001925400000110000000fe40000017b50000031b30000003404000023b60000018243000003f4300000ae3500001f626000013105000012f23000014f13000027e01000014f1400002cb60000015a50000001b60000025a6000001810000000a40200002ba3000002e706000013503000007a60000015703000012101000013f21000013a31000024f05000012f54000010f2300000af40000021a3000001625400002c10000001910000000be5400000f40300002660500001ca01000026a21000009a4000001110100000171000000f405000013e40000013f3100001d205000013f51000013e5000000b404000010101000002b62000010f5400001af5000002510100002062100000fe2000001910500000be53000003f12000007b6000000ae5400000ab41000018104000003e14000003e2300000d10000001560300000ff3400000a40400000072500001450300002eb50000010f3000001d70400001d62100001710400000ae51000014243000005b5000001373000000b50400000f102000026101000026a05000011b23000013100000016105000023101000009301000012105000028a0400000c10000000e103000013501000007b5100001250200000a504000006603000010e2000000161000000ff4100000161300002bb50000001a30000006b5100002010200003370300001010500002bb60000027e4000000d603000006b4000000350200000b500000012f2100000fb5100000b405000012f51000012f53000024630000001a50000014104000008b2000001962600001862600000510000003210000000340200000fe31000009a5100000ff40000002a5000000a403000008b30000008b60000002a60000004b40000010f5300000a40500000f10500000ff5000001762600002171400000d10400000be2000001660600000f503000012b50000016626000001a60000013e3400002860500000c103000013f3200000ff1200000e10600000b10200000410000000bf5400003460500001ae1000000af31000014f0300001f72400001b730000003e51000020a4000000ff3200000234000000ff52000014f5400000ff54000024f30000012501000013e31000003f10000021a20000005721000015621000006b20000034606000013f3400000064000000671000000af5400000bf31000001b4000001223100000910300000db13000003e5400001f20400001c704000015b6000000810000001125100001ab02000009a6100000bb51000014b0500000a21000000af12000002b52000003e0300001cb50000001b41000003501000015a60000012e5000002161200001b500000003f5000002b34000000c106000001b3000000710400000ab5200000b10500001363500002e70400000f502000017b3000000610300000ca50000009b0100000b400000032b50000012103000012e24000031a60000008b6200001810100000ae3200000f24200000bf12000006610000006b6000001110500000a105000023b50000010103000010e2400000171200000a61200000a50300001f102000010f2000001ca6000001d20400000f730000012e2100000bf5200000340500000bf53000008106000000b60000035a40000002b31000012f2400000510300001d606000007b63000004101000001b20000006b62000008a3000000ae40000002b41000001220000002b6100000ae50000020a5000000af5100001af40000010f24000019725000012f43000003500000012e3000002660400000f10400001910100000710600000ff3100000eb60000024f0200002273000000610600003070400000310300001e20500000be10000003f51000000a05000006612000010f43000031a40000012625000005b2100000d254000014e0500000fe32000004b6300000b50200000a73000001610100000a10000001164200001565000000c253000013740000003f42000000100000012e0100000b232000007a5000001062500001da2100000e100000035a60000001612000030306000002101000004106000014100000001103000012631000015102000031602000003b5200001970300001f605000022f4000000cb6000001165100001670300001af0200000925300002c703000019623000015a2100000222000002e65000000d10500001862100000f63500000d70600002e303000003105000000101000006a2000003171000000060500000c10500001350000000b103000019102000025a0300001810200000e646000002b6300001be20000003f23000007704000001b12000014f0200000eb4000001ae40000001b10000007214000022e30000012f4000002cb5000000f64200001970400000621300000ae3400001972400001cb30000017102000009706000011730000003f53000017b60000003f5400000af3200001bf10000002106000016102000009105000006303000004a60000011330000016b61000001101000008104000007b50000031b50000002623000000b6300001431200001d604000021b5000002cb03000020a21000002a4100001772100000235000002b71000000af3400003560300003424000001c60200000bf4300000da2100000525300001870300003161000000d62100000010600000425100001110300002740300001cb41000012f01000006a41000010100000021a60000018704000000621000019a6000000c64600000610100000c72100000af41000012e40000000a41000001a10000008a60000022e1000000350300001f603000031702000027e2000001710000000020100000324300000d654000018603000031a5000000a635000002740000009a4200001e10000001525000000210000000f10100000964200000c65300001bf40000025a5000000b632000005105000024404000024f42000008636000018a21000004105000027f4100001f704000021a5000002b610000027e43000006b5000001ca21000000a6000000fe52000027b0300000e101000000b40000003100000015a6100000f00000002620500000cb2100000924000000222100002240400002ba60000022f42000000a4000001ea4000000125300002171000000965300001be10000030b0300000e00000000762600000864000000e703000003104000003400000018625000009626000030703000006646000028204000024100000009b6100001ca50000024e54000027f01000000251000009613000021a40000013e30000024e0400000bf4000001762500000fe50000024e02000016621000002a4200002750100000e10500000d103000020640000002102000009b40000022f51000005642000022e54000001105000022e12000013f20000027e2500000464600000c10100000670300000b10100000be5000002e10000002740100000d00000000a74000000d606000003f1400001bf2000002161000000be5200001660300000c00000000b00000000162000000010500000a102000032b30000007100000005653000003e04000005a5000001f604000004651000027e0300000910100001ae30000006a50000011721000021b30000002a61000008102000006b03000024e3100000d106000002210000028606000002321000027e54000003f0200000be40000027f5000000900000002740400000c10200002250100000060100000b104000005a60000025a4000000a500000016a21000003643000001a41000027e53000002646000000a61000007103000001641000017b4000000be31000022401000013f50000006102000002a4000002610000000a10400000ca4000001ae5000001f60600001cb04000009106000007000000009640000024e1500002750400000810500001bf3100001e640000001340000024f0400000600000000aa4100000671300000be3000000ae12000013a21000000646000002b30000002620000003f03000024405000020100000000703000012f5000000d704000001653000013e20000005101000032b4000000d705000005703000024e1400000161600000410300000d604000009703000011b40000007721000024500000031b6000002860400000c70300002240500000710500000cb4000000500000000d10200000610500000065100001d60500002740200000400000000161500002450500002740500001e60500000be4100001af41000003102000001b50000006a5100001ae1200000eb21000003e5000000af3500001b501000003e53000020b4000002250500000bf20000027f2300000ae4200000300000000275000000510600001be2400000a103000013f30000014404000004102000014f43000017a3000000910400001b401000024e05000024403000002b6000002660600000810300002610400002440100000210300000110200001bf30000012e20000023b40000001a4000001e60600002ca60000009a53000015a04000011b5000000310100002240300000200000000272100002510300000100000001a501000031a30000033b60000024f34000002a3000000710200001be43000000103000018606000025203000022f50000024e30000003e4200001ae35000006104000000705000005b60000014f52000014e54000014e23000014f0500000ae3000002410200001b40300002c704000024f1500001a401000007703000022f34000014e03000000000000007a1400000aa5100001d603000023103000002105000006a13000021b40000006a4000000110600000af20000022102000009b51000001716000013f42000005104000002a52000001a20000019705000013e2100002110300000060300000410400003310000001b50300001a60200001cb2100001ae5400002ba20000002b40000000102000022f4100000d626000034603000005a5300001a40400001cb31000002a5100002b74000001da0500000e72100001cb6100001d104000014502000009a41000003e12000012403000012f31000006a61000001312000014400000006a60000032b60
  | 8 => 0x403000000f31000000f40000000e43000000e01000000500000000e25000000400000000e54000000404000000e53000000504000000402000000405000000f23000000101000000f54000000f30000000b50000000e20000000105000000502000000f01000000f21000000f51000000f53000000501000000231000000103000000e24000000f20000000e21000000f24000000f43000000625000000631000000100000000e51000000000000000104000000e30000000f25000000e40000000102000000a31000000f50000000401000000e23000000503000000e50000000e41000000624000000e31000000505000000f41
  | _ => 0
def Z_I (s : ℕ) := bar 324 (Sgen 324 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 3 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 3 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 38 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 38 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 54 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 204 0 = true := (@span_join (Z_I 4) 150 0 54 h_4_0 h_4_150)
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
theorem h_5_1200 : span (Z_I 5) 24 1200 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1224 0 = true := (@span_join (Z_I 5) 1200 0 24 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200)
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
theorem h_6_2100 : span (Z_I 6) 126 2100 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2226 0 = true := (@span_join (Z_I 6) 2100 0 126 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100)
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
theorem h_7_1050 : span (Z_I 7) 40 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1090 0 = true := (@span_join (Z_I 7) 1050 0 40 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526375679972435626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 324 9 (fun x : Fin 6 → Bool => (3526375679972435626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (1 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526375679972435626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [11, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 13]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526375679972435626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_130135__k10

theorem PEqualNP.Outside.V_meta_130135__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526375679972435626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526375679972435626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_130135__k10.upper, PEqualNP.Outside.V_meta_130135__k10.lower⟩
